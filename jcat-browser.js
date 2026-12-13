/* JCAT v1 browser reader (spec §12.6). Zero runtime dependencies.
   Query planner: block-wise streaming merge/intersection (spec §12.4
   recommendation). Posting blocks are fetched lazily as the merge
   advances; a small limit over a broad filter transfers only the
   blocks needed, not the full matching set. Public API and the
   on-disk format are unchanged from the spec reference reader. */

function assert(condition, message) {
  if (!condition) throw new Error(`JCAT: ${message}`);
}

function compareKey(a, b, type) {
  if (type === 'number') return a < b ? -1 : a > b ? 1 : 0;
  if (type === 'boolean') return Number(a) - Number(b);
  const aa = Array.from(a, ch => ch.codePointAt(0));
  const bb = Array.from(b, ch => ch.codePointAt(0));
  const n = Math.min(aa.length, bb.length);
  for (let i = 0; i < n; i++) {
    if (aa[i] !== bb[i]) return aa[i] < bb[i] ? -1 : 1;
  }
  return aa.length < bb.length ? -1 : aa.length > bb.length ? 1 : 0;
}

function tokenize(value) {
  return Array.from(new Set(value.normalize('NFKC').toLowerCase().match(/[\p{L}\p{N}]+/gu) || []));
}

function prefixUpperBound(prefix) {
  const chars = Array.from(prefix, ch => ch.codePointAt(0));
  for (let i = chars.length - 1; i >= 0; i--) {
    if (chars[i] < 0x10ffff) {
      return String.fromCodePoint(...chars.slice(0, i), chars[i] + 1);
    }
  }
  return null;
}

function stableStringify(value) {
  if (Array.isArray(value)) return `[${value.map(stableStringify).join(',')}]`;
  if (value && typeof value === 'object') {
    return `{${Object.keys(value).sort().map(key => `${JSON.stringify(key)}:${stableStringify(value[key])}`).join(',')}}`;
  }
  return JSON.stringify(value);
}

function encodeCursor(value) {
  const bytes = new TextEncoder().encode(JSON.stringify(value));
  let binary = '';
  for (const byte of bytes) binary += String.fromCharCode(byte);
  return btoa(binary).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/g, '');
}

function decodeCursor(token) {
  try {
    const base64 = token.replace(/-/g, '+').replace(/_/g, '/') + '='.repeat((4 - token.length % 4) % 4);
    const binary = atob(base64);
    const bytes = Uint8Array.from(binary, ch => ch.charCodeAt(0));
    return JSON.parse(new TextDecoder().decode(bytes));
  } catch {
    throw new Error('JCAT: invalid cursor');
  }
}

function isPrimitive(value) {
  return value === null || ['string', 'number', 'boolean'].includes(typeof value);
}

function normalizeConditions(value, field) {
  if (isPrimitive(value)) {
    assert(value !== null, `null is not indexable for filter on "${field}"`);
    return [{ op: '$eq', value }];
  }
  assert(value && typeof value === 'object' && !Array.isArray(value), `filter for "${field}" must be a primitive or operator object`);
  const keys = Object.keys(value);
  assert(keys.length > 0 && keys.every(key => ['$eq', '$in', '$gt', '$gte', '$lt', '$lte', '$prefix'].includes(key)), `unsupported operator in filter for "${field}"`);
  assert(!(keys.includes('$in') && keys.length > 1), `$in cannot be combined with other operators for "${field}"`);
  const conditions = [];
  for (const op of keys) {
    const v = value[op];
    if (op === '$in') {
      assert(Array.isArray(v), `$in for "${field}" must be an array`);
      for (const item of v) assert(isPrimitive(item) && item !== null, `$in values for "${field}" must be non-null primitives`);
      conditions.push({ op, value: v });
    } else if (op === '$prefix') {
      assert(typeof v === 'string', `$prefix for "${field}" must be a string`);
      conditions.push({ op, value: v });
    } else {
      assert(isPrimitive(v) && v !== null, `${op} for "${field}" must be a non-null primitive`);
      conditions.push({ op, value: v });
    }
  }
  return conditions;
}

function conditionMatches(key, condition, type) {
  const { op, value } = condition;
  if (op === '$eq') return compareKey(key, value, type) === 0;
  if (op === '$in') return value.some(item => compareKey(key, item, type) === 0);
  if (op === '$gt') return compareKey(key, value, type) > 0;
  if (op === '$gte') return compareKey(key, value, type) >= 0;
  if (op === '$lt') return compareKey(key, value, type) < 0;
  if (op === '$lte') return compareKey(key, value, type) <= 0;
  if (op === '$prefix') return key.startsWith(value);
  return false;
}

function childMayMatch(child, conditions, type) {
  for (const c of conditions) {
    const minToValue = c.op === '$prefix' ? compareKey(child.maxKey, c.value, type) : compareKey(child.maxKey, c.value, type);
    const maxToValue = c.op === '$prefix' ? compareKey(child.minKey, c.value, type) : compareKey(child.minKey, c.value, type);
    let possible = true;
    if (c.op === '$eq') possible = minToValue >= 0 && maxToValue <= 0;
    else if (c.op === '$in') possible = c.value.some(v => compareKey(child.minKey, v, type) <= 0 && compareKey(child.maxKey, v, type) >= 0);
    else if (c.op === '$gt') possible = compareKey(child.maxKey, c.value, type) > 0;
    else if (c.op === '$gte') possible = compareKey(child.maxKey, c.value, type) >= 0;
    else if (c.op === '$lt') possible = compareKey(child.minKey, c.value, type) < 0;
    else if (c.op === '$lte') possible = compareKey(child.minKey, c.value, type) <= 0;
    else if (c.op === '$prefix') {
      const upper = prefixUpperBound(c.value);
      possible = compareKey(child.maxKey, c.value, type) >= 0 && (upper === null || compareKey(child.minKey, upper, type) < 0);
    }
    if (!possible) return false;
  }
  return true;
}

const DEFAULT_MAX_RESPONSE_BYTES = 64 * 1024 * 1024; // 64 MiB per file
const DEFAULT_MAX_JSON_DEPTH = 512;

function jsonDepth(value, seen = 0) {
  if (value === null || typeof value !== 'object') return seen;
  let max = seen;
  const children = Array.isArray(value) ? value : Object.values(value);
  for (const child of children) {
    const d = jsonDepth(child, seen + 1);
    if (d > max) max = d;
  }
  return max;
}

export async function openCatalogue(manifestUrl, options = {}) {
  const fetchImpl = options.fetch || globalThis.fetch;
  assert(typeof fetchImpl === 'function', 'fetch is not available; provide options.fetch');
  const manifestURL = new URL(manifestUrl, globalThis.location?.href || 'http://localhost/').href;
  const cache = new Map();
  const maxCacheEntries = options.maxCacheEntries ?? 256;
  assert(Number.isSafeInteger(maxCacheEntries) && maxCacheEntries > 0, 'maxCacheEntries must be a positive safe integer');
  // Spec §15: treat all catalogue content as untrusted. Caps are generous
  // defaults (real pages/nodes are far smaller) and configurable.
  const maxResponseBytes = options.maxResponseBytes ?? DEFAULT_MAX_RESPONSE_BYTES;
  assert(Number.isSafeInteger(maxResponseBytes) && maxResponseBytes > 0, 'maxResponseBytes must be a positive safe integer');
  const maxJsonDepth = options.maxJsonDepth ?? DEFAULT_MAX_JSON_DEPTH;
  assert(Number.isSafeInteger(maxJsonDepth) && maxJsonDepth > 0, 'maxJsonDepth must be a positive safe integer');
  // Phase 7.1: bound simultaneous network fetches. The limiter lives in
  // fetchText so every resource kind (nodes, postings, pages) shares one
  // cap; cache hits never touch the network and bypass it.
  const maxConcurrentFetches = options.maxConcurrentFetches ?? 8;
  assert(Number.isSafeInteger(maxConcurrentFetches) && maxConcurrentFetches > 0, 'maxConcurrentFetches must be a positive safe integer');
  let fetchesInFlight = 0;
  const fetchWaiters = [];
  async function acquireFetchSlot() {
    if (fetchesInFlight < maxConcurrentFetches) { fetchesInFlight++; return; }
    await new Promise(resolve => fetchWaiters.push(resolve));
    fetchesInFlight++;
  }
  function releaseFetchSlot() {
    fetchesInFlight--;
    const next = fetchWaiters.shift();
    if (next) next();
  }

  async function fetchText(url) {
    if (cache.has(url)) {
      const existing = cache.get(url);
      cache.delete(url);
      cache.set(url, existing);
      return existing;
    }
    const pending = (async () => {
      await acquireFetchSlot();
      try {
        const response = await fetchImpl(url);
        if (!response.ok) throw new Error(`JCAT: HTTP ${response.status} fetching ${url}`);
        const declared = Number(response.headers?.get?.('content-length'));
        if (Number.isFinite(declared) && declared > maxResponseBytes) {
          throw new Error(`JCAT: response too large (${declared} bytes > ${maxResponseBytes}) fetching ${url}`);
        }
        const text = await response.text();
        if (text.length > maxResponseBytes) {
          throw new Error(`JCAT: response too large (${text.length} chars > ${maxResponseBytes}) fetching ${url}`);
        }
        return text;
      } finally {
        releaseFetchSlot();
      }
    })().catch(error => {
      cache.delete(url);
      throw error;
    });
    cache.set(url, pending);
    while (cache.size > maxCacheEntries) cache.delete(cache.keys().next().value);
    return pending;
  }

  async function fetchJSON(url) {
    const text = await fetchText(url);
    let value;
    try { value = JSON.parse(text); }
    catch { throw new Error(`JCAT: invalid JSON at ${url}`); }
    assert(jsonDepth(value) <= maxJsonDepth, `JSON nesting too deep at ${url}`);
    return value;
  }

  const manifest = await fetchJSON(manifestURL);
  assert(manifest && typeof manifest === 'object' && !Array.isArray(manifest), 'manifest must be a JSON object');
  assert(manifest.format === 'jcat' && manifest.version === 1, 'unsupported manifest format or version');
  assert(Number.isSafeInteger(manifest.recordCount) && manifest.recordCount >= 0, 'manifest.recordCount must be a non-negative safe integer');
  assert(typeof manifest.revision === 'string' && manifest.revision.length > 0, 'manifest.revision must be a non-empty string');
  assert(manifest.storage && typeof manifest.storage === 'object', 'manifest.storage must be an object');
  assert(manifest.storage.encoding === 'jsonl', 'only JSONL storage is supported by this reader');
  assert(Number.isInteger(manifest.storage.recordsPerPage) && manifest.storage.recordsPerPage > 0, 'invalid storage.recordsPerPage');
  assert(Number.isInteger(manifest.storage.pageDigits) && manifest.storage.pageDigits >= 1 && manifest.storage.pageDigits <= 32, 'invalid storage.pageDigits');
  assert(typeof manifest.storage.pagePath === 'string' && (manifest.storage.pagePath.match(/\{page\}/g) || []).length === 1, 'storage.pagePath must contain exactly one {page}');
  assert(manifest.indexes && typeof manifest.indexes === 'object' && !Array.isArray(manifest.indexes), 'manifest.indexes must be an object');
  for (const [field, ix] of Object.entries(manifest.indexes)) {
    assert(ix && typeof ix === 'object' && ['string', 'number', 'boolean'].includes(ix.type) && typeof ix.root === 'string' && ix.root.length > 0,
      `invalid index descriptor for "${field}"`);
  }
  if (manifest.textIndex !== null && manifest.textIndex !== undefined) {
    const ti = manifest.textIndex;
    assert(typeof ti === 'object' && typeof ti.root === 'string' && ti.root.length > 0 &&
      Array.isArray(ti.fields) && ti.fields.length > 0 && ti.fields.every(f => typeof f === 'string') &&
      ti.tokenizer === 'unicode-word-v1', 'invalid textIndex descriptor');
  }
  if (manifest.recordIdField !== null && manifest.recordIdField !== undefined) {
    assert(typeof manifest.recordIdField === 'string', 'manifest.recordIdField must be a string or null');
    assert(manifest.indexes[manifest.recordIdField], 'manifest.recordIdField must be an indexed field');
  }

  function resolvePath(relativePath) {
    assert(typeof relativePath === 'string' && relativePath.length > 0, 'catalogue paths must be non-empty strings');
    assert(!relativePath.startsWith('/') && !relativePath.includes('\\') && !relativePath.includes('?') && !relativePath.includes('#') && !/^[a-z][a-z0-9+.-]*:/i.test(relativePath), 'catalogue paths must be relative URL paths');
    for (const segment of relativePath.split('/')) {
      let decoded;
      try { decoded = decodeURIComponent(segment); } catch { throw new Error('JCAT: malformed URL path encoding'); }
      assert(decoded !== '.' && decoded !== '..' && !decoded.includes('/') && !decoded.includes('\\'), 'catalogue path traversal is not allowed');
    }
    const resolved = new URL(relativePath, manifestURL);
    const base = new URL('.', manifestURL);
    assert(resolved.origin === base.origin && resolved.pathname.startsWith(base.pathname), 'catalogue path escapes the manifest directory');
    return resolved.href;
  }

  async function loadNode(relativePath) {
    const node = await fetchJSON(resolvePath(relativePath));
    assert(node && typeof node === 'object' && !Array.isArray(node), `invalid index node: ${relativePath}`);
    assert(node.format === 'jcat-index' && node.version === 1, `invalid index node: ${relativePath}`);
    assert(node.kind === 'leaf' || node.kind === 'internal', `invalid index node kind: ${relativePath}`);
    assert(typeof node.indexId === 'string' && node.indexId.length > 0, `invalid index node indexId: ${relativePath}`);
    assert(typeof node.field === 'string' && node.field.length > 0, `invalid index node field: ${relativePath}`);
    assert(['string', 'number', 'boolean'].includes(node.keyType), `invalid index node keyType: ${relativePath}`);
    if (node.kind === 'leaf') {
      assert(Array.isArray(node.entries), `leaf node entries must be an array: ${relativePath}`);
    } else {
      assert(Array.isArray(node.children) && node.children.length > 0, `internal node children must be a non-empty array: ${relativePath}`);
      for (const child of node.children) {
        assert(child && typeof child === 'object' && 'minKey' in child && 'maxKey' in child && typeof child.path === 'string' && child.path.length > 0,
          `invalid internal child descriptor: ${relativePath}`);
      }
    }
    return node;
  }

  // ---- Streaming query planner (Phase 4) ----
  // Each predicate becomes a lazy async iterator of docIds in the requested
  // order. Posting blocks are fetched one at a time, only when the merge
  // advances into them, so broad filters with a small limit transfer a
  // bounded amount of index data. No format or public-API change.

  async function fetchPostingBlock(descriptor, indexId, field, key, block) {
    const name = `${descriptor.path}/${String(block).padStart(6, '0')}.json`;
    const page = await fetchJSON(resolvePath(name));
    assert(page.format === 'jcat-postings' && page.version === 1, `invalid postings page: ${name}`);
    assert(page.indexId === indexId && page.field === field && compareKey(page.key, key, typeof key) === 0, `postings page identity mismatch: ${name}`);
    assert(page.block === block && Array.isArray(page.docIds), `invalid postings block: ${name}`);
    const blockCount = Math.ceil(descriptor.count / descriptor.blockSize);
    const wantLen = block < blockCount - 1 ? descriptor.blockSize : descriptor.count - block * descriptor.blockSize;
    assert(page.docIds.length === wantLen, `postings block size mismatch for ${field}: ${name}`);
    // Spec §7.4/§7.7 bounds: valid range and strictly increasing within block.
    let prev = -1;
    for (const id of page.docIds) {
      assert(Number.isSafeInteger(id) && id >= 0 && id < manifest.recordCount, `postings docId out of range for ${field}: ${name}`);
      assert(id > prev, `postings not strictly increasing for ${field}: ${name}`);
      prev = id;
    }
    return page.docIds;
  }

  // Cursor over one key's posting list. Order 'asc' walks blocks 0..n-1
  // left-to-right; 'desc' walks blocks n-1..0 right-to-left. `after` seeks:
  // asc skips ids <= after, desc skips ids >= after.
  async function* postingStream(indexId, field, key, descriptor, order, after) {
    if (Array.isArray(descriptor.inline)) {
      const ids = descriptor.inline;
      assert(ids.length === descriptor.count, `postings count mismatch for ${field}`);
      let prevInline = -1;
      for (const id of ids) {
        assert(Number.isSafeInteger(id) && id >= 0 && id < manifest.recordCount, `postings docId out of range for ${field}`);
        assert(id > prevInline, `postings not strictly increasing for ${field}`);
        prevInline = id;
      }
      if (order === 'asc') {
        for (const id of ids) if (id > after) yield id;
      } else {
        for (let i = ids.length - 1; i >= 0; i--) if (ids[i] < after) yield ids[i];
      }
      return;
    }
    assert(Number.isSafeInteger(descriptor.count) && descriptor.count >= 0, `invalid postings count for ${field}`);
    assert(Number.isSafeInteger(descriptor.blockSize) && descriptor.blockSize > 0, `invalid postings blockSize for ${field}`);
    const blockCount = Math.ceil(descriptor.count / descriptor.blockSize);
    if (order === 'asc') {
      // Seek: find the first block whose last id is > after (binary search
      // over blocks; each probe is one fetch, usually served from cache on
      // the scan pass). Ids <= after inside the boundary block are skipped.
      let startBlock = 0;
      if (after >= 0 && blockCount > 0) {
        let lo = 0, hi = blockCount; // hi is exclusive; answer in [lo, hi]
        while (lo < hi) {
          const mid = (lo + hi) >> 1;
          const ids = await fetchPostingBlock(descriptor, indexId, field, key, mid);
          if (ids.length === 0 || ids[ids.length - 1] <= after) lo = mid + 1;
          else hi = mid;
        }
        startBlock = lo;
      }
      for (let b = startBlock; b < blockCount; b++) {
        const ids = await fetchPostingBlock(descriptor, indexId, field, key, b);
        for (const id of ids) if (id > after) yield id;
      }
    } else {
      // Seek (desc): find the last block whose first id is < after.
      let startBlock = blockCount - 1;
      if (after < manifest.recordCount && blockCount > 0) {
        let lo = 0, hi = blockCount - 1, ans = -1; // largest block with first id < after
        while (lo <= hi) {
          const mid = (lo + hi) >> 1;
          const ids = await fetchPostingBlock(descriptor, indexId, field, key, mid);
          if (ids.length > 0 && ids[0] < after) { ans = mid; lo = mid + 1; }
          else hi = mid - 1;
        }
        startBlock = ans;
      }
      for (let b = startBlock; b >= 0; b--) {
        const ids = await fetchPostingBlock(descriptor, indexId, field, key, b);
        for (let i = ids.length - 1; i >= 0; i--) if (ids[i] < after) yield ids[i];
      }
    }
  }

  // Collect leaf entries whose keys satisfy all conditions, pruning internal
  // subtrees whose ranges cannot match. Children are fetched concurrently
  // (bounded by the shared fetch limiter in fetchText — Phase 7.1), but
  // per-child results are concatenated in tree order, so the returned
  // entry sequence is identical to the sequential walk.
  async function collectEntries(index, conditions) {
    const root = await loadNode(index.root);
    const keyType = index.type;
    async function visit(node) {
      if (node.kind === 'leaf') {
        const mine = [];
        for (const entry of node.entries) {
          if (conditions.every(c => conditionMatches(entry.key, c, keyType))) mine.push(entry);
        }
        return mine;
      }
      const branches = [];
      for (const child of node.children) {
        if (childMayMatch(child, conditions, keyType)) {
          branches.push(loadNode(child.path).then(visit));
        }
      }
      const parts = await Promise.all(branches);
      return parts.flat();
    }
    return visit(root);
  }

  // Wrap a source stream with a peekable head.
  function peekable(source) {
    return {
      source,
      head: undefined,
      hasHead: false,
      done: false,
      async advance() {
        const next = await this.source.next();
        this.done = next.done;
        this.hasHead = !next.done;
        this.head = next.done ? undefined : next.value;
        return this;
      },
    };
  }

  // K-way merge (union) of per-key streams with duplicate suppression.
  // Direction-aware: asc takes the minimum head, desc the maximum head.
  async function* mergeUnion(streams, order) {
    const heads = streams.map(s => peekable(s));
    for (const h of heads) await h.advance();
    let last = null;
    for (;;) {
      let best = null;
      for (const h of heads) {
        if (!h.hasHead) continue;
        if (best === null || (order === 'asc' ? h.head < best.head : h.head > best.head)) best = h;
      }
      if (!best) return;
      const value = best.head;
      await best.advance();
      if (value === last) continue;
      last = value;
      yield value;
    }
  }

  // One predicate (field value or text token) as a merged docId stream.
  // `sizeHint` (sum of matching posting counts) times query ordering for
  // fail-fast intersection ordering in buildStreams.
  async function predicateStream(index, field, conditions, order, after) {
    const entries = await collectEntries(index, conditions);
    let sizeHint = 0;
    for (const e of entries) sizeHint += e.postings.count;
    const indexId = field === '$text' ? '_text' : new URL(index.root, manifestURL).pathname.split('/').slice(-2, -1)[0];
    const streams = entries.map(e => postingStream(indexId, field, e.key, e.postings, order, after));
    return { stream: mergeUnion(streams, order), sizeHint };
  }

  function fieldStream(field, value, order, after) {
    const index = manifest.indexes?.[field];
    assert(index, `field "${field}" is not indexed`);
    const conditions = normalizeConditions(value, field);
    if (conditions.some(c => c.op === '$prefix') && index.type !== 'string') throw new Error(`JCAT: $prefix requires a string index: ${field}`);
    for (const c of conditions) {
      if (c.op !== '$prefix' && c.op !== '$in' && typeof c.value !== index.type) throw new Error(`JCAT: filter type mismatch for "${field}"; expected ${index.type}`);
      if (c.op === '$in' && c.value.some(v => typeof v !== index.type)) throw new Error(`JCAT: $in type mismatch for "${field}"; expected ${index.type}`);
    }
    return predicateStream(index, field, conditions, order, after);
  }

  function textStreams(text, order, after) {
    assert(manifest.textIndex?.root, 'catalogue has no full-text index');
    assert(typeof text === 'string', '$text must be a string');
    const terms = tokenize(text);
    if (!terms.length) return Promise.resolve([{ stream: (async function* () {})(), sizeHint: 0 }]);
    const textIndex = { root: manifest.textIndex.root, type: 'string' };
    return Promise.all(terms.map(term =>
      predicateStream(textIndex, '$text', [{ op: '$eq', value: term }], order, after)));
  }

  // Build the per-predicate streams for a filter, ordered smallest-first so
  // a selective predicate empties the intersection quickly. Returns null
  // for an empty filter (caller falls back to the docId range scan).
  async function buildStreams(filter, order, after) {
    assert(filter && typeof filter === 'object' && !Array.isArray(filter), 'filter must be an object');
    const parts = [];
    for (const [field, value] of Object.entries(filter)) {
      if (field === '$text') parts.push(...await textStreams(value, order, after));
      else {
        assert(!field.startsWith('$'), `unsupported top-level filter operator: ${field}`);
        parts.push(await fieldStream(field, value, order, after));
      }
    }
    if (!parts.length) return null;
    parts.sort((a, b) => a.sizeHint - b.sizeHint);
    return parts.map(p => p.stream);
  }

  // AND-intersection of docId streams in `order`. Lazy: consumes only as
  // far as the caller pulls, with one-head lookahead per stream.
  async function* intersectStreams(streams, order) {
    if (!streams.length) return;
    const heads = streams.map(s => peekable(s));
    for (const h of heads) await h.advance();
    for (;;) {
      if (heads.some(h => !h.hasHead)) return;
      // Target is the most-advanced head: asc -> maximum, desc -> minimum.
      // Every head behind the target advances toward it; a head equal to
      // the target in all streams is a match.
      let target;
      for (const h of heads) {
        if (target === undefined || (order === 'asc' ? h.head > target : h.head < target)) target = h.head;
      }
      let matched = true;
      for (const h of heads) {
        if (h.head !== target) { matched = false; break; }
      }
      if (matched) {
        for (const h of heads) await h.advance();
        yield target;
      } else {
        for (const h of heads) {
          while (h.hasHead && (order === 'asc' ? h.head < target : h.head > target)) await h.advance();
        }
      }
    }
  }

  async function fetchDataPage(pageNumber) {
    const digits = manifest.storage.pageDigits ?? 8;
    const pageName = manifest.storage.pagePath.replace('{page}', String(pageNumber).padStart(digits, '0'));
    const body = await fetchText(resolvePath(pageName));
    const records = body.split(/\r?\n/).filter(line => line.length > 0).map((line, i) => {
      try { return JSON.parse(line); }
      catch { throw new Error(`JCAT: invalid JSONL record ${i} in ${pageName}`); }
    });
    return records;
  }

  async function get(docId) {
    assert(Number.isSafeInteger(docId) && docId >= 0 && docId < manifest.recordCount, 'docId is out of range');
    const rpp = manifest.storage.recordsPerPage;
    const pageNo = Math.floor(docId / rpp);
    const ordinal = docId % rpp;
    const rows = await fetchDataPage(pageNo);
    assert(ordinal < rows.length, `record address ${docId} does not exist in its data page`);
    return rows[ordinal];
  }

  async function getById(value) {
    const field = manifest.recordIdField;
    assert(field, 'manifest does not declare recordIdField');
    // Short-circuit: pull at most two ids from the equality stream.
    const { stream } = await fieldStream(field, value, 'asc', -1);
    const first = await stream.next();
    if (first.done) return null;
    const second = await stream.next();
    assert(second.done, `recordIdField "${field}" is not unique`);
    return get(first.value);
  }

  async function* query(options = {}) {
    const filter = options.filter || {};
    const order = options.order || 'asc';
    const limit = options.limit ?? 100;
    const batchSize = options.batchSize ?? 24;
    const fields = options.fields || null;
    assert(order === 'asc' || order === 'desc', 'order must be "asc" or "desc"');
    assert(Number.isSafeInteger(limit) && limit >= 0, 'limit must be a non-negative safe integer');
    assert(Number.isSafeInteger(batchSize) && batchSize > 0, 'batchSize must be a positive safe integer');
    if (fields !== null) assert(Array.isArray(fields) && fields.every(f => typeof f === 'string'), 'fields must be an array of strings');

    let after = order === 'asc' ? -1 : manifest.recordCount;
    if (options.cursor) {
      const decoded = decodeCursor(options.cursor);
      assert(decoded.v === 1 && decoded.revision === manifest.revision && decoded.order === order && decoded.filter === stableStringify(filter), 'cursor belongs to a different catalogue revision, filter, or ordering');
      after = decoded.after;
      assert(Number.isSafeInteger(after), 'cursor has invalid position');
      assert(after >= -1 && after <= manifest.recordCount, 'cursor position out of range');
    }

    const streams = await buildStreams(filter, order, after);
    let candidates = [];
    let hasMore = false;
    if (streams === null) {
      // Empty filter: scan the docId range directly (bounded by limit).
      if (order === 'asc') {
        const start = Math.max(0, after + 1);
        for (let id = start; id < manifest.recordCount && candidates.length < limit; id++) candidates.push(id);
        hasMore = after + 1 + candidates.length < manifest.recordCount;
      } else {
        const start = Math.min(manifest.recordCount - 1, after - 1);
        for (let id = start; id >= 0 && candidates.length < limit; id--) candidates.push(id);
        hasMore = after - 1 - candidates.length >= 0;
      }
    } else {
      // Pull at most limit+1 from the merge: limit for this call, plus one
      // lookahead to decide done/nextCursor without another query round.
      const merged = intersectStreams(streams, order);
      for (;;) {
        if (candidates.length >= limit) break;
        const next = await merged.next();
        if (next.done) break;
        candidates.push(next.value);
      }
      if (candidates.length === limit) {
        const extra = await merged.next();
        hasMore = !extra.done;
      }
    }

    if (candidates.length === 0) {
      yield { records: [], docIds: [], nextCursor: null, done: true };
      return;
    }

    for (let start = 0; start < candidates.length; start += batchSize) {
      const ids = candidates.slice(start, start + batchSize);
      const rpp = manifest.storage.recordsPerPage;
      const pageNos = Array.from(new Set(ids.map(id => Math.floor(id / rpp))));
      const pageRows = new Map();
      await Promise.all(pageNos.map(async pageNo => pageRows.set(pageNo, await fetchDataPage(pageNo))));
      const records = ids.map(id => {
        const pageNo = Math.floor(id / rpp);
        const ordinal = id % rpp;
        const record = pageRows.get(pageNo)[ordinal];
        assert(record !== undefined, `record address ${id} is missing`);
        if (!fields) return record;
        const projected = {};
        for (const field of fields) if (Object.hasOwn(record, field)) projected[field] = record[field];
        return projected;
      });
      const lastId = ids.at(-1);
      const isFinalBatch = start + batchSize >= candidates.length;
      const nextCursor = isFinalBatch && hasMore
        ? encodeCursor({ v: 1, revision: manifest.revision, order, filter: stableStringify(filter), after: lastId })
        : null;
      yield { records, docIds: ids, nextCursor, done: isFinalBatch && !hasMore };
    }
  }

  async function count(filter = {}) {
    assert(filter && typeof filter === 'object' && !Array.isArray(filter), 'filter must be an object');
    const streams = await buildStreams(filter, 'asc', -1);
    if (streams === null) return manifest.recordCount;
    let n = 0;
    for await (const _id of intersectStreams(streams, 'asc')) n++;
    return n;
  }

  function search(text, options = {}) {
    const filter = { ...(options.filter || {}), $text: text };
    return query({ ...options, filter });
  }

  return Object.freeze({
    manifest,
    get,
    getById,
    query,
    search,
    count,
    clearCache() { cache.clear(); }
  });
}
