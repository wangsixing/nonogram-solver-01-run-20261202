// Nonogram solver: exact DP line solving + propagation + backtracking search.
// Reads /input/<id>/puzzle.txt for each instance, writes /output/<id>/solution.txt.
// Deterministic: search is bounded by a total node budget, never by the wall clock.
// Node 22, no dependencies, plain JavaScript.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Search node budget per puzzle, scaled by size (nodes = search() calls).
// Chosen so the whole 10-puzzle set stays far inside the 60 s wall on practice.
function nodeBudget(width, height) {
  // Test-only override (never set by the grader).
  if (process.env.MAKEFUN_NODE_BUDGET) return Number(process.env.MAKEFUN_NODE_BUDGET);
  const cells = width * height;
  if (cells <= 700) return 4000;
  if (cells <= 1300) return 8000;
  if (cells <= 2600) return 15000;
  return 3000; // Big puzzles are cracked by line assignment + probing, not DFS.
}

// Global probe cap per puzzle (all probeFixpoint calls combined).
function probeCap(width, height) {
  const cells = width * height;
  if (cells <= 700) return 60000;
  if (cells <= 1300) return 100000;
  if (cells <= 2600) return 150000;
  return 70000;
}

// Probe budget per puzzle (cap on tentative assignments; the fixpoint loop
// usually terminates well before it). Big puzzles get a small root budget:
// single-cell probing barely dents them until a line is assigned.
function probeBudget(width, height) {
  if (process.env.MAKEFUN_PROBE_BUDGET) return Number(process.env.MAKEFUN_PROBE_BUDGET);
  const cells = width * height;
  if (cells <= 700) return 30000;
  if (cells <= 1300) return 60000;
  if (cells <= 2600) return 60000;
  return 15000;
}

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(/\s+/).map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

// ---------------------------------------------------------------------------
// Exact line solver.
// line: Int8Array of length n with UNKNOWN/FILLED/EMPTY.
// clue: array of block lengths.
// scratch: preallocated buffers (F, B, prefF, prefE, diff).
// Returns: -1 on contradiction, otherwise the number of cells newly deduced
// (and writes deductions into `line` in place).
// Uses forward/backward DP tables: F[j][i] = first j blocks fit in [0,i),
// B[j][i] = blocks j..k-1 fit in [i,n). A cell can be filled iff some block
// covers it in a globally consistent placement; empty iff some placement
// leaves it uncovered.
// ---------------------------------------------------------------------------
function solveLine(line, clue, sc) {
  const n = line.length;
  const k = clue.length;
  const W = n + 1;
  const { F, B, prefF, prefE, diff } = sc;

  for (let i = 0; i < n; i++) {
    prefF[i + 1] = prefF[i] + (line[i] === FILLED ? 1 : 0);
    prefE[i + 1] = prefE[i] + (line[i] === EMPTY ? 1 : 0);
  }
  const noFilled = (a, b) => prefF[b] - prefF[a] === 0;
  const noEmpty = (a, b) => prefE[b] - prefE[a] === 0;

  F.fill(0, 0, (k + 1) * W);
  B.fill(0, 0, (k + 1) * W);

  // F[0][i]: no filled cell in [0,i).
  F[0] = 1;
  for (let i = 1; i <= n; i++) F[i] = (F[i - 1] && line[i - 1] !== FILLED) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const c = clue[j - 1];
    const base = j * W;
    const prevBase = (j - 1) * W;
    for (let i = 0; i <= n; i++) {
      let ok = 0;
      // Cell i-1 empty: blocks fit in [0,i-1).
      if (i > 0 && F[base + i - 1] && line[i - 1] !== FILLED) ok = 1;
      // Block j-1 ends exactly at i-1: occupies [i-c, i).
      const s = i - c;
      if (!ok && s >= 0 && noEmpty(s, i)) {
        if (s === 0) {
          if (j === 1) ok = 1;
        } else if (F[prevBase + s - 1] && line[s - 1] !== FILLED) {
          ok = 1;
        }
      }
      F[base + i] = ok;
    }
  }
  if (!F[k * W + n]) return -1;

  // B[k][i]: no filled cell in [i,n).
  B[k * W + n] = 1;
  for (let i = n - 1; i >= 0; i--) B[k * W + i] = (B[k * W + i + 1] && line[i] !== FILLED) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const c = clue[j];
    const base = j * W;
    const nextBase = (j + 1) * W;
    for (let i = n; i >= 0; i--) {
      let ok = 0;
      // Cell i empty: blocks fit in [i+1,n).
      if (i < n && B[base + i + 1] && line[i] !== FILLED) ok = 1;
      // Block j starts exactly at i: occupies [i, i+c).
      const e = i + c;
      if (!ok && e <= n && noEmpty(i, e)) {
        if (e === n) {
          if (j === k - 1) ok = 1;
        } else if (B[nextBase + e + 1] && line[e] !== FILLED) {
          ok = 1;
        }
      }
      B[base + i] = ok;
    }
  }

  // Filled-possible via a difference array over placements.
  diff.fill(0, 0, n + 1);
  for (let j = 0; j < k; j++) {
    const c = clue[j];
    const fBase = j * W;
    const bBase = (j + 1) * W;
    for (let s = 0; s + c <= n; s++) {
      const e = s + c;
      if (!noEmpty(s, e)) continue;
      if (s > 0 && line[s - 1] === FILLED) continue;
      if (e < n && line[e] === FILLED) continue;
      const prevOk = s === 0 ? j === 0 : (F[fBase + s - 1] && line[s - 1] !== FILLED);
      if (!prevOk) continue;
      const nextOk = e === n ? j === k - 1 : (B[bBase + e + 1] && line[e] !== FILLED);
      if (!nextOk) continue;
      diff[s]++;
      diff[e]--;
    }
  }

  let deduced = 0;
  let run = 0;
  for (let p = 0; p < n; p++) {
    run += diff[p];
    const canFill = run > 0;
    let canEmpty = false;
    for (let j = 0; j <= k; j++) {
      if (F[j * W + p] && B[j * W + p + 1]) { canEmpty = true; break; }
    }
    if (!canFill && !canEmpty) return -1;
    if (line[p] === UNKNOWN) {
      if (canFill && !canEmpty) { line[p] = FILLED; deduced++; }
      else if (canEmpty && !canFill) { line[p] = EMPTY; deduced++; }
    }
  }
  return deduced;
}

// Count consistent placements of a line (exact, capped at CAP) via the same
// forward DP but summing counts instead of booleans.
const COUNT_CAP = 1000000;
function countPlacements(line, clue, sc) {
  const n = line.length;
  const k = clue.length;
  const W = n + 1;
  const { C, prefF, prefE } = sc;
  for (let i = 0; i < n; i++) {
    prefF[i + 1] = prefF[i] + (line[i] === FILLED ? 1 : 0);
    prefE[i + 1] = prefE[i] + (line[i] === EMPTY ? 1 : 0);
  }
  const noEmpty = (a, b) => prefE[b] - prefE[a] === 0;
  C.fill(0, 0, (k + 1) * W);
  C[0] = 1;
  for (let i = 1; i <= n; i++) C[i] = (C[i - 1] && line[i - 1] !== FILLED) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const c = clue[j - 1];
    const base = j * W;
    const prevBase = (j - 1) * W;
    for (let i = 0; i <= n; i++) {
      let sum = 0;
      if (i > 0 && line[i - 1] !== FILLED) sum += C[base + i - 1];
      const s = i - c;
      if (s >= 0 && noEmpty(s, i)) {
        if (s === 0) {
          if (j === 1) sum += 1;
        } else if (line[s - 1] !== FILLED) {
          sum += C[prevBase + s - 1];
        }
      }
      C[base + i] = sum > COUNT_CAP ? COUNT_CAP : sum;
    }
  }
  return C[k * W + n];
}

// Backward placement counts: CB[j][i] = number of ways to place blocks
// j..k-1 within cells [i, n), respecting known cells (capped at COUNT_CAP).
// Fills sc.CB; returns CB[0][0], the line's total placement count.
function countFrom(line, clue, sc) {
  const n = line.length;
  const k = clue.length;
  const W = n + 1;
  const { CB, prefF, prefE } = sc;
  for (let i = 0; i < n; i++) {
    prefF[i + 1] = prefF[i] + (line[i] === FILLED ? 1 : 0);
    prefE[i + 1] = prefE[i] + (line[i] === EMPTY ? 1 : 0);
  }
  const noEmpty = (a, b) => prefE[b] - prefE[a] === 0;
  CB.fill(0, 0, (k + 1) * W);
  // CB[k][i]: no blocks left, valid iff no filled cell in [i, n).
  CB[k * W + n] = 1;
  for (let i = n - 1; i >= 0; i--) CB[k * W + i] = (CB[k * W + i + 1] && line[i] !== FILLED) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const c = clue[j];
    const base = j * W;
    const nextBase = (j + 1) * W;
    for (let i = n; i >= 0; i--) {
      let sum = 0;
      // Cell i empty: remaining blocks fit in [i+1, n).
      if (i < n && line[i] !== FILLED) sum += CB[base + i + 1];
      // Block j starts at i: occupies [i, i+c).
      const e = i + c;
      if (e <= n && noEmpty(i, e)) {
        if (e === n) {
          if (j === k - 1) sum += 1;
        } else if (line[e] !== FILLED) {
          sum += CB[nextBase + e + 1];
        }
      }
      CB[base + i] = sum > COUNT_CAP ? COUNT_CAP : sum;
    }
  }
  return CB[0];
}

// The rank-th consistent placement of a line (0-based, lexicographic order
// of block starts), built by unranking with the backward counts. Returns an
// Int8Array of FILLED/EMPTY, or null if rank is out of range. `sc` must
// have CB filled by countFrom for the same line/clue.
function nthPlacement(line, clue, rank, sc) {
  const n = line.length;
  const k = clue.length;
  const W = n + 1;
  const { CB, prefF, prefE } = sc;
  for (let i = 0; i < n; i++) {
    prefF[i + 1] = prefF[i] + (line[i] === FILLED ? 1 : 0);
    prefE[i + 1] = prefE[i] + (line[i] === EMPTY ? 1 : 0);
  }
  const noFilled = (a, b) => prefF[b] - prefF[a] === 0;
  const noEmpty = (a, b) => prefE[b] - prefE[a] === 0;
  // Rank out of range (in particular the empty-clue case, whose only
  // placement is rank 0): CB[0] holds the total from countFrom.
  if (rank >= CB[0]) return null;
  const out = new Int8Array(n).fill(EMPTY);
  let pos = 0;
  let r = rank;
  for (let j = 0; j < k; j++) {
    const c = clue[j];
    let rem = 0;
    for (let t = j + 1; t < k; t++) rem += clue[t] + 1;
    const lastStart = n - c - rem;
    let placed = false;
    for (let s = pos; s <= lastStart; s++) {
      // Gap cells [pos, s) must hold no filled cell; once one appears, no
      // later start can work either.
      if (!noFilled(pos, s)) break;
      if (!noEmpty(s, s + c)) continue;
      if (s + c < n && line[s + c] === FILLED) continue;
      let ways;
      if (s + c === n) ways = (j === k - 1) ? 1 : 0;
      else ways = CB[(j + 1) * W + s + c + 1];
      if (ways === 0) continue;
      if (r < ways) {
        for (let i = s; i < s + c; i++) out[i] = FILLED;
        pos = s + c + 1;
        placed = true;
        break;
      }
      r -= ways;
    }
    if (!placed) return null;
  }
  // Remaining cells [pos, n) must hold no filled cell (pos may exceed n
  // when the last block ends exactly at n, which is fine).
  if (pos < n && !noFilled(pos, n)) return null;
  return out;
}

// Does a fully-known line (grid cells from `start`, stepping `step`, length
// `n`) match `clue` exactly? Used to verify a claimed solution.
function lineMatches(grid, start, step, n, clue) {
  let run = 0;
  let bi = 0;
  for (let i = 0; i < n; i++) {
    if (grid[start + i * step] === FILLED) {
      run++;
    } else if (run > 0) {
      if (bi >= clue.length || clue[bi] !== run) return false;
      bi++;
      run = 0;
    }
  }
  if (run > 0) {
    if (bi >= clue.length || clue[bi] !== run) return false;
    bi++;
  }
  return bi === clue.length;
}

// ---------------------------------------------------------------------------
// Puzzle solver: propagation with a work queue, then DFS search.
// ---------------------------------------------------------------------------
class Solver {
  constructor(puzzle) {
    this.W = puzzle.width;
    this.H = puzzle.height;
    this.rows = puzzle.rows;
    this.cols = puzzle.cols;
    this.grid = new Int8Array(this.W * this.H); // UNKNOWN
    this.nodes = 0;
    this.budget = nodeBudget(this.W, this.H);
    this.totalProbes = 0;
    this.probeCap = probeCap(this.W, this.H);
    this.assignNodes = 0;
    this.assignNodeCap = 60;
    const maxN = Math.max(this.W, this.H);
    let maxK = 0;
    for (const c of [...this.rows, ...this.cols]) if (c.length > maxK) maxK = c.length;
    this.lineBuf = new Int8Array(maxN);
    // Scratch buffers reused by every line solve (no per-call allocation).
    this.sc = {
      F: new Uint8Array((maxK + 1) * (maxN + 1)),
      B: new Uint8Array((maxK + 1) * (maxN + 1)),
      C: new Float64Array((maxK + 1) * (maxN + 1)),
      CB: new Float64Array((maxK + 1) * (maxN + 1)),
      prefF: new Int32Array(maxN + 1),
      prefE: new Int32Array(maxN + 1),
      diff: new Int32Array(maxN + 1),
    };
  }

  // Extract line `idx` (0..H-1 rows, H..H+W-1 cols) into lineBuf and return
  // [n, clue]. The line's cells are in lineBuf[0..n).
  extractLine(idx) {
    const { W, H, grid, lineBuf } = this;
    if (idx < H) {
      for (let x = 0; x < W; x++) lineBuf[x] = grid[idx * W + x];
      return [W, this.rows[idx]];
    }
    const x = idx - H;
    for (let y = 0; y < H; y++) lineBuf[y] = grid[y * W + x];
    return [H, this.cols[x]];
  }

  // Solve line `idx` in place; write deductions back to the grid.
  // Returns -1 on contradiction, else an array of changed positions.
  solveLineInto(idx) {
    const { W, H, grid, lineBuf } = this;
    const [n, clue] = this.extractLine(idx);
    const sub = lineBuf.subarray(0, n);
    const d = solveLine(sub, clue, this.sc);
    if (d < 0) return -1;
    if (d === 0) return [];
    const changed = [];
    if (idx < H) {
      for (let x = 0; x < W; x++) {
        if (grid[idx * W + x] !== lineBuf[x]) {
          grid[idx * W + x] = lineBuf[x];
          changed.push(x);
        }
      }
    } else {
      const x = idx - H;
      for (let y = 0; y < H; y++) {
        if (grid[y * W + x] !== lineBuf[y]) {
          grid[y * W + x] = lineBuf[y];
          changed.push(y);
        }
      }
    }
    return changed;
  }

  // Propagate to a fixed point from the given dirty-line queue.
  // Returns false on contradiction. If `fixedOut` is given, every cell
  // index newly determined during this call is pushed onto it.
  propagate(queue, dirty, fixedOut) {
    const { W, H } = this;
    while (queue.length > 0) {
      const idx = queue.pop();
      dirty[idx] = 0;
      const changed = this.solveLineInto(idx);
      if (changed === -1) return false;
      if (changed.length === 0) continue;
      if (fixedOut) {
        if (idx < H) {
          for (const x of changed) fixedOut.push(idx * W + x);
        } else {
          const x = idx - H;
          for (const y of changed) fixedOut.push(y * W + x);
        }
      }
      // Enqueue only the crossing lines of cells that actually changed.
      if (idx < H) {
        for (const x of changed) {
          const li = H + x;
          if (!dirty[li]) { dirty[li] = 1; queue.push(li); }
        }
      } else {
        for (const y of changed) {
          if (!dirty[y]) { dirty[y] = 1; queue.push(y); }
        }
      }
    }
    return true;
  }

  propagateAll() {
    const total = this.H + this.W;
    const queue = [];
    const dirty = new Uint8Array(total);
    for (let i = 0; i < total; i++) { dirty[i] = 1; queue.push(i); }
    return this.propagate(queue, dirty);
  }

  // Propagate starting from one cell's row and column. Returns false on
  // contradiction. `fixedOut` collects newly determined cell indices.
  propagateFromCell(cell, fixedOut) {
    const { W, H } = this;
    const queue = [];
    const dirty = new Uint8Array(H + W);
    const y = Math.floor(cell / W);
    const x = cell % W;
    dirty[y] = 1; queue.push(y);
    dirty[H + x] = 1; queue.push(H + x);
    return this.propagate(queue, dirty, fixedOut);
  }

  // Tentatively assign cell `c` to `value`, propagate, and report whether the
  // assignment contradicts. The trial grid is always discarded: the caller's
  // grid is restored exactly, never aliased to the trial array.
  tryValue(c, value) {
    const saved = this.grid;
    const trial = saved.slice();
    this.grid = trial;
    trial[c] = value;
    const ok = this.propagateFromCell(c, []);
    this.grid = saved;
    return ok;
  }

  // Probing (failed-literal detection) to a fixpoint: for each unknown cell,
  // tentatively assign it FILLED and EMPTY in turn and propagate; if one
  // value contradicts, the cell is fixed to the other. Only cells in the row
  // or column of a newly fixed cell are re-probed. Deterministic: probe
  // order follows cell index, and the total probe count is capped.
  // Returns { probes, ok }: ok is false if the grid is found unsatisfiable
  // (a fix's propagation contradicts, or both values of a cell contradict).
  // A fix is only sound while the grid is satisfiable, so callers must
  // abandon the branch when ok is false instead of trusting later fixes.
  probeFixpoint(maxProbes) {
    const { W, H } = this;
    const total = W * H;
    const inProbe = new Uint8Array(total);
    const stack = [];
    const enqueueCell = (c) => {
      if (this.grid[c] === UNKNOWN && !inProbe[c]) { inProbe[c] = 1; stack.push(c); }
    };
    const enqueueCrossings = (cell) => {
      const y = Math.floor(cell / W);
      const x = cell % W;
      for (let xx = 0; xx < W; xx++) enqueueCell(y * W + xx);
      for (let yy = 0; yy < H; yy++) enqueueCell(yy * W + x);
    };
    for (let i = total - 1; i >= 0; i--) enqueueCell(i);
    let probes = 0;
    const fixed = [];
    // Fix cell c to value and propagate the consequence. Returns false if
    // the fix itself contradicts (grid unsatisfiable).
    const fixCell = (c, value) => {
      this.grid[c] = value;
      fixed.length = 0;
      const ok = this.propagateFromCell(c, fixed);
      if (!ok) return false;
      enqueueCrossings(c);
      for (const f of fixed) enqueueCrossings(f);
      return true;
    };
    while (stack.length > 0 && probes < maxProbes && this.totalProbes < this.probeCap) {
      const c = stack.pop();
      inProbe[c] = 0;
      if (this.grid[c] !== UNKNOWN) continue;
      // Try FILLED: a contradiction fixes the cell to EMPTY, and vice versa.
      probes++;
      this.totalProbes++;
      if (!this.tryValue(c, FILLED)) {
        if (!fixCell(c, EMPTY)) return { probes, ok: false };
        continue;
      }
      probes++;
      this.totalProbes++;
      if (!this.tryValue(c, EMPTY)) {
        if (!fixCell(c, FILLED)) return { probes, ok: false };
        continue;
      }
    }
    return { probes, ok: true };
  }

  // Verify a fully-known grid against every clue. Only a grid that passes
  // this is a solution; probing after a guessed line assignment can fill a
  // grid with unsound deductions (a wrong guess makes the grid
  // unsatisfiable, so one-sided contradictions no longer force a value),
  // so every "solved" claim goes through here before it is believed.
  verifyGrid() {
    const { W, H, grid } = this;
    for (let y = 0; y < H; y++) {
      if (!lineMatches(grid, y * W, 1, W, this.rows[y])) return false;
    }
    for (let x = 0; x < W; x++) {
      if (!lineMatches(grid, x, W, H, this.cols[x])) return false;
    }
    return true;
  }

  // Exact placement count of line `idx` (capped at COUNT_CAP).
  countLine(idx) {
    const [n, clue] = this.extractLine(idx);
    return countPlacements(this.lineBuf.subarray(0, n), clue, this.sc);
  }

  // The placement of line `idx` at lexicographic rank `rank` (0-based), or
  // null if out of range. Used to try typical (central) placements first:
  // the leftmost placements of a random puzzle's line are extreme and
  // usually incompatible with the crossing lines.
  placementAt(idx, rank) {
    const [n, clue] = this.extractLine(idx);
    const line = this.lineBuf.subarray(0, n);
    countFrom(line, clue, this.sc);
    return nthPlacement(line, clue, rank, this.sc);
  }

  // Enumerate all consistent placements of line `idx` (cap at `cap`).
  // Each placement is an Int8Array of length n (FILLED/EMPTY).
  enumPlacements(idx, cap) {
    const { W, H, grid } = this;
    let n;
    let clue;
    const line = this.lineBuf;
    if (idx < H) {
      n = W;
      clue = this.rows[idx];
      for (let x = 0; x < W; x++) line[x] = grid[idx * W + x];
    } else {
      const x = idx - H;
      n = H;
      clue = this.cols[x];
      for (let y = 0; y < H; y++) line[y] = grid[y * W + x];
    }
    const k = clue.length;
    const out = [];
    const cur = new Int8Array(n);
    const place = (j, start) => {
      if (out.length >= cap) return;
      if (j === k) {
        for (let i = start; i < n; i++) {
          if (line[i] === FILLED) return;
          cur[i] = EMPTY;
        }
        out.push(cur.slice());
        return;
      }
      const c = clue[j];
      let rem = 0;
      for (let t = j + 1; t < k; t++) rem += clue[t] + 1;
      const lastStart = n - c - rem;
      for (let s = start; s <= lastStart; s++) {
        if (out.length >= cap) return;
        let ok = true;
        for (let i = start; i < s; i++) if (line[i] === FILLED) { ok = false; break; }
        if (!ok) continue;
        for (let i = s; i < s + c; i++) if (line[i] === EMPTY) { ok = false; break; }
        if (!ok) continue;
        if (s + c < n && line[s + c] === FILLED) continue;
        for (let i = start; i < s; i++) cur[i] = EMPTY;
        for (let i = s; i < s + c; i++) cur[i] = FILLED;
        if (s + c < n) cur[s + c] = EMPTY;
        place(j + 1, s + c + 1);
      }
    };
    place(0, 0);
    return { placements: out, n };
  }

  unknowns() {
    let u = 0;
    for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === UNKNOWN) u++;
    return u;
  }

  isSolved() {
    for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === UNKNOWN) return false;
    return true;
  }

  // DFS search. Returns a solved grid (Int8Array) or null.
  // this.nodes counts total search() calls (monotonic: never reset on backtrack,
  // so the budget caps total work deterministically).
  search() {
    this.nodes++;
    if (this.nodes > this.budget) return null;
    if (this.isSolved()) return this.grid;

    // Pick the unsolved line with the fewest consistent placements (exact DP
    // count), which minimises the branching factor.
    const total = this.H + this.W;
    let bestIdx = -1;
    let bestCount = Infinity;
    for (let idx = 0; idx < total; idx++) {
      let hasUnknown = false;
      if (idx < this.H) {
        for (let x = 0; x < this.W; x++) if (this.grid[idx * this.W + x] === UNKNOWN) { hasUnknown = true; break; }
      } else {
        const x = idx - this.H;
        for (let y = 0; y < this.H; y++) if (this.grid[y * this.W + x] === UNKNOWN) { hasUnknown = true; break; }
      }
      if (!hasUnknown) continue;
      const c = this.countLine(idx);
      if (c === 0) return null; // Contradiction (should not happen post-propagate).
      if (c < bestCount) {
        bestCount = c;
        bestIdx = idx;
        if (c === 2) break;
      }
    }
    if (bestIdx === -1) return this.grid; // No unknowns left.

    if (bestCount <= 64) {
      const { placements } = this.enumPlacements(bestIdx, 64);
      for (const p of placements) {
        const saved = this.grid.slice();
        if (bestIdx < this.H) {
          for (let x = 0; x < this.W; x++) this.grid[bestIdx * this.W + x] = p[x];
        } else {
          const x = bestIdx - this.H;
          for (let y = 0; y < this.H; y++) this.grid[y * this.W + x] = p[y];
        }
        const queue = [];
        const dirty = new Uint8Array(total);
        if (bestIdx < this.H) {
          for (let x = 0; x < this.W; x++) { dirty[this.H + x] = 1; queue.push(this.H + x); }
        } else {
          for (let y = 0; y < this.H; y++) { dirty[y] = 1; queue.push(y); }
        }
        if (this.propagate(queue, dirty)) {
          const res = this.search();
          if (res) return res;
        }
        this.grid = saved;
        if (this.nodes > this.budget) return null;
      }
      return null;
    }

    // Too many placements: branch on a single unknown cell of that line.
    let cell = -1;
    if (bestIdx < this.H) {
      for (let x = 0; x < this.W; x++) {
        if (this.grid[bestIdx * this.W + x] === UNKNOWN) { cell = bestIdx * this.W + x; break; }
      }
    } else {
      const x = bestIdx - this.H;
      for (let y = 0; y < this.H; y++) {
        if (this.grid[y * this.W + x] === UNKNOWN) { cell = y * this.W + x; break; }
      }
    }
    for (const v of [FILLED, EMPTY]) {
      const saved = this.grid.slice();
      this.grid[cell] = v;
      const queue = [];
      const dirty = new Uint8Array(total);
      const y = Math.floor(cell / this.W);
      const x = cell % this.W;
      dirty[y] = 1; queue.push(y);
      dirty[this.H + x] = 1; queue.push(this.H + x);
      if (this.propagate(queue, dirty)) {
        const res = this.search();
        if (res) return res;
      }
      this.grid = saved;
      if (this.nodes > this.budget) return null;
    }
    return null;
  }

  // Line assignment + probing: assign the most-constrained unsolved line to
  // each of its first few placements in turn; after each, propagate and
  // probe to a fixpoint. One fixed line anchors every crossing line, so
  // probing (nearly useless at the root of a big puzzle) can then cascade.
  // Recursive: if probing stalls, assign another line, up to maxDepth.
  // Deterministic: placement order is fixed, all budgets are probe/node
  // counts, never wall-clock. Returns true if the puzzle is solved.
  assignLines(depth, maxDepth, tryLimit, enumerateCap, probePerLevel) {
    this.assignNodes++;
    if (this.assignNodes > this.assignNodeCap) return false;
    if (this.isSolved()) return this.verifyGrid();
    if (depth >= maxDepth) return false;
    const total = this.H + this.W;
    let bestIdx = -1;
    let bestCount = Infinity;
    for (let idx = 0; idx < total; idx++) {
      let hasUnknown = false;
      if (idx < this.H) {
        for (let x = 0; x < this.W; x++) if (this.grid[idx * this.W + x] === UNKNOWN) { hasUnknown = true; break; }
      } else {
        const x = idx - this.H;
        for (let y = 0; y < this.H; y++) if (this.grid[y * this.W + x] === UNKNOWN) { hasUnknown = true; break; }
      }
      if (!hasUnknown) continue;
      const c = this.countLine(idx);
      if (c === 0) return false;
      if (c < bestCount) {
        bestCount = c;
        bestIdx = idx;
        if (c <= 2) break;
      }
    }
    if (bestIdx === -1) return this.isSolved() && this.verifyGrid();
    // Try placements spread across the line's placement order (median first,
    // then quartiles, then octiles): central placements are typical of a
    // random planted grid, while the leftmost ones are extreme and usually
    // incompatible with the crossing lines. `bestCount` is the line's exact
    // placement count (up to the DP cap); ranks are fractions of it.
    const fracs = [0.5, 0.25, 0.75, 0.125, 0.375, 0.625, 0.875];
    let tried = 0;
    for (const f of fracs) {
      if (tried >= tryLimit) break;
      if (this.totalProbes > this.probeCap) return false;
      const rank = Math.floor(bestCount * f);
      const p = this.placementAt(bestIdx, rank);
      if (!p) continue;
      const saved = this.grid.slice();
      if (bestIdx < this.H) {
        for (let x = 0; x < this.W; x++) this.grid[bestIdx * this.W + x] = p[x];
      } else {
        const x = bestIdx - this.H;
        for (let y = 0; y < this.H; y++) this.grid[y * this.W + x] = p[y];
      }
      const queue = [];
      const dirty = new Uint8Array(total);
      if (bestIdx < this.H) {
        for (let x = 0; x < this.W; x++) { dirty[this.H + x] = 1; queue.push(this.H + x); }
      } else {
        for (let y = 0; y < this.H; y++) { dirty[y] = 1; queue.push(y); }
      }
      if (!this.propagate(queue, dirty)) { this.grid = saved; continue; }
      tried++;
      let done = false;
      if (this.isSolved()) {
        // A guess can fill the grid with unsound probe deductions; only a
        // grid that verifies against every clue counts as solved.
        done = this.verifyGrid();
      } else {
        const pr = this.probeFixpoint(probePerLevel);
        if (pr.ok) {
          if (this.isSolved()) done = this.verifyGrid();
          else done = this.assignLines(depth + 1, maxDepth, tryLimit, enumerateCap, probePerLevel);
        }
      }
      if (done) return true;
      this.grid = saved;
    }
    return false;
  }

  solve() {
    const dbg = !!process.env.MAKEFUN_DEBUG;
    const tA = Date.now();
    if (!this.propagateAll()) return { grid: this.grid, solved: false, nodes: this.nodes, probes: this.totalProbes };
    if (dbg) console.error('  propagateAll', Date.now() - tA + 'ms, unknowns=' + this.unknowns());
    if (this.isSolved()) return { grid: this.grid, solved: true, nodes: this.nodes, probes: this.totalProbes };
    const tB = Date.now();
    const rootProbe = this.probeFixpoint(probeBudget(this.W, this.H));
    if (dbg) console.error('  probeFixpoint', Date.now() - tB + 'ms, probes=' + this.totalProbes + ', ok=' + rootProbe.ok + ', unknowns=' + this.unknowns());
    if (!rootProbe.ok) return { grid: this.grid, solved: false, nodes: this.nodes, probes: this.totalProbes };
    if (this.isSolved()) return { grid: this.grid, solved: this.verifyGrid(), nodes: this.nodes, probes: this.totalProbes };
    const tC = Date.now();
    const cells = this.W * this.H;
    const maxDepth = cells <= 2600 ? 2 : 5;
    if (this.assignLines(0, maxDepth, 5, 300, 12000)) {
      if (dbg) console.error('  lineAssignments', Date.now() - tC + 'ms, nodes=' + this.assignNodes + ', probes=' + this.totalProbes + ', unknowns=' + this.unknowns());
      return { grid: this.grid, solved: true, nodes: this.nodes, probes: this.totalProbes };
    }
    if (dbg) console.error('  lineAssignments failed', Date.now() - tC + 'ms, nodes=' + this.assignNodes + ', probes=' + this.totalProbes + ', unknowns=' + this.unknowns());
    // Cell-by-cell DFS is a useful fallback for small/medium puzzles, but
    // hopeless once thousands of cells are unknown: skip it for big puzzles
    // rather than burning the wall budget.
    if (cells > 2600) return { grid: this.grid, solved: false, nodes: this.nodes, probes: this.totalProbes };
    const tD = Date.now();
    const res = this.search();
    if (dbg) console.error('  search', Date.now() - tD + 'ms, nodes=' + this.nodes + ', unknowns=' + this.unknowns());
    if (res) return { grid: res, solved: this.verifyGrid(), nodes: this.nodes, probes: this.totalProbes };
    return { grid: this.grid, solved: false, nodes: this.nodes, probes: this.totalProbes };
  }
}

function gridToText(grid, width, height) {
  const out = [];
  for (let y = 0; y < height; y++) {
    let row = '';
    for (let x = 0; x < width; x++) row += grid[y * width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

function main() {
  const ids = readdirSync(INPUT_DIR).sort();
  for (const id of ids) {
    const puzzle = parsePuzzle(readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8'));
    const solver = new Solver(puzzle);
    const t0 = Date.now();
    const { grid, solved, probes } = solver.solve();
    if (process.env.MAKEFUN_DEBUG) {
      console.error(id, puzzle.width + 'x' + puzzle.height, 'solved=' + solved,
        'nodes=' + solver.nodes, 'probes=' + probes, 'unknownsLeft=' + solver.unknowns(),
        ((Date.now() - t0) / 1000).toFixed(2) + 's');
    }
    mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
    writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), gridToText(grid, puzzle.width, puzzle.height));
  }
}

main();
