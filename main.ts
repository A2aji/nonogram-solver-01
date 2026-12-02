// Nonogram solver: exact line solving, propagation, probing, MRV search.
//
// One line is solved exactly with forward/backward dynamic programs over block
// placements. F[i][j]: the first j blocks fit in the first i cells with cell
// i-1 empty (or i == 0), so a block placed at i has its separator already
// accounted for. A[i][j]: the first j blocks fit in the first i cells, plain.
// B[i][j]: blocks j.. fit in cells i..n-1, plain. A cell is possibly filled
// iff some block covering it is consistent with F on the left and B on the
// right (plus its separator cells); possibly empty iff some split of blocks
// before/after it is consistent with A and B. A cell forced in all placements
// is deduced; no placement at all means contradiction.
//
// Propagation runs lines to a fixed point over a queue; setting a cell
// re-queues only its crossing line. At a search node only the branched cell's
// row and column are seeded, the parent already being at a fixed point.
// Probing (depth 0 and 1) tries both values of every unknown cell on a
// scratch copy; a contradiction forces the other value. Search branches on
// the line with the fewest consistent placements (counting DP, capped), then
// the unknown cell whose fill probability is closest to 1/2, likelier value
// first. Grids are copied per search node.
//
// Work-budgeted, never clock-budgeted, so two runs write identical bytes:
// one work unit per line solve / placement-count call. Per puzzle the cap is
// the work used so far plus cells * 600 (puzzles up to 2,500 cells) or a flat
// 30,000 for the 60-70 tier, with a 600,000 global backstop. Puzzles run
// smallest first. An unsolved puzzle still gets a valid-format grid
// (unknowns written as '.'), so every instance stays answered.
//
// Reads only MAKEFUN_INPUT_DIR (default /input), writes only
// MAKEFUN_OUTPUT_DIR (default /output). No clock, no randomness, no network.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const GLOBAL_WORK_LIMIT = 600000;
const PLACEMENT_CAP = 4096;
const CAP = PLACEMENT_CAP + 1;

let workUsed = 0;
let propSet = 0;

// Scratch buffers, sized by the largest side in the set; reused, never
// allocated per line solve. S = maxSide + 1, the DP stride.
let S = 0;
let F;
let A;
let B;
let cntF;
let cntB;
let emptyPref;
let diff;
let diffCnt;
let probs;
let forced;
let lineCells;

// Per-puzzle state.
let W = 0;
let H = 0;
let rowClues = null;
let colClues = null;

// Propagation queue scratch.
let rowInQ;
let colInQ;
const rowStack = [];
const colStack = [];

function initScratch(maxSide) {
  S = maxSide + 1;
  const sz = S * S;
  F = new Uint8Array(sz);
  A = new Uint8Array(sz);
  B = new Uint8Array(sz);
  cntF = new Int32Array(sz);
  cntB = new Int32Array(sz);
  emptyPref = new Int32Array(maxSide + 1);
  diff = new Int32Array(maxSide + 1);
  diffCnt = new Int32Array(maxSide + 1);
  probs = new Int32Array(maxSide);
  forced = new Int8Array(maxSide);
  lineCells = new Int8Array(maxSide);
  rowInQ = new Uint8Array(maxSide);
  colInQ = new Uint8Array(maxSide);
}

// Exact line solve. cells[0..n-1] holds known values (0 unknown, 1 filled,
// 2 empty), clue[0..k-1] the block lengths. forced[0..n-1] receives the
// deductions (0 = none). Returns -1 on contradiction, 0 when consistent with
// no new deduction, 1 when consistent with deductions. One work unit.
function solveLine(cells, n, clue, k) {
  workUsed++;
  const s = S;
  F.fill(0);
  A.fill(0);
  B.fill(0);
  for (let i = 0; i < n; i++) forced[i] = 0;
  emptyPref[0] = 0;
  for (let i = 0; i < n; i++) emptyPref[i + 1] = emptyPref[i] + (cells[i] === EMPTY ? 1 : 0);
  // Ascending pass: F transitions and the A recurrence. A placement of block
  // j-1 ending at i-1 composes with F[i-b][j-1], whose placements all leave
  // cell i-b-1 empty, so blocks never end up adjacent.
  F[0] = 1;
  A[0] = 1;
  for (let i = 0; i <= n; i++) {
    for (let j = 0; j <= k; j++) {
      const idx = i * s + j;
      if (i > 0) {
        let v = 0;
        if (cells[i - 1] !== FILLED && A[(i - 1) * s + j]) v = 1;
        if (!v && j > 0) {
          const b = clue[j - 1];
          if (i >= b && emptyPref[i] - emptyPref[i - b] === 0 && F[(i - b) * s + j - 1]) v = 1;
        }
        A[idx] = v;
      }
      if (i < n && F[idx]) {
        if (cells[i] !== FILLED) F[(i + 1) * s + j] = 1;
        if (j < k) {
          const b = clue[j];
          if (i + b <= n && emptyPref[i + b] - emptyPref[i] === 0) {
            if (i + b === n) F[n * s + j + 1] = 1;
            else if (cells[i + b] !== FILLED) F[(i + b + 1) * s + j + 1] = 1;
          }
        }
      }
    }
  }
  if (!A[n * s + k]) return -1;
  // Descending pass: the B recurrence.
  B[n * s + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    for (let j = k; j >= 0; j--) {
      let v = 0;
      if (cells[i] !== FILLED && B[(i + 1) * s + j]) v = 1;
      if (!v && j < k) {
        const b = clue[j];
        if (i + b <= n && emptyPref[i + b] - emptyPref[i] === 0) {
          if (i + b === n) {
            if (j + 1 === k) v = 1;
          } else if (cells[i + b] !== FILLED && B[(i + b + 1) * s + j + 1]) v = 1;
        }
      }
      B[i * s + j] = v;
    }
  }
  // Possibly filled: mark every cell covered by a placement consistent on
  // both sides, via a difference array over valid block placements.
  for (let i = 0; i <= n; i++) diff[i] = 0;
  for (let j = 0; j < k; j++) {
    const b = clue[j];
    for (let st = 0; st + b <= n; st++) {
      if (!F[st * s + j]) continue;
      if (emptyPref[st + b] - emptyPref[st] !== 0) continue;
      const e = st + b - 1;
      if (e + 1 === n) {
        if (j + 1 !== k) continue;
      } else if (cells[e + 1] === FILLED || !B[(e + 2) * s + j + 1]) continue;
      diff[st]++;
      diff[st + b]--;
    }
  }
  let anyForced = false;
  let run = 0;
  for (let i = 0; i < n; i++) {
    run += diff[i];
    const pf = run > 0;
    let pe = false;
    if (cells[i] !== FILLED) {
      for (let j = 0; j <= k; j++) {
        if (A[i * s + j] && B[(i + 1) * s + j]) {
          pe = true;
          break;
        }
      }
    }
    if (cells[i] === UNKNOWN) {
      if (!pf && !pe) return -1;
      if (pf && !pe) {
        forced[i] = FILLED;
        anyForced = true;
      } else if (pe && !pf) {
        forced[i] = EMPTY;
        anyForced = true;
      }
    }
  }
  return anyForced ? 1 : 0;
}

// Count consistent placements of a line (capped at CAP) and fill probs[i]
// with the capped count of placements where cell i is filled. Returns the
// capped total, 0 when the line is contradictory. One work unit.
function analyzeLine(cells, n, clue, k) {
  workUsed++;
  const s = S;
  cntF.fill(0);
  cntB.fill(0);
  emptyPref[0] = 0;
  for (let i = 0; i < n; i++) emptyPref[i + 1] = emptyPref[i] + (cells[i] === EMPTY ? 1 : 0);
  cntF[0] = 1;
  for (let i = 0; i < n; i++) {
    for (let j = 0; j <= k; j++) {
      const c = cntF[i * s + j];
      if (!c) continue;
      if (cells[i] !== FILLED) {
        const t = cntF[(i + 1) * s + j] + c;
        cntF[(i + 1) * s + j] = t > CAP ? CAP : t;
      }
      if (j < k) {
        const b = clue[j];
        if (i + b <= n && emptyPref[i + b] - emptyPref[i] === 0) {
          if (i + b === n) {
            const t = cntF[n * s + j + 1] + c;
            cntF[n * s + j + 1] = t > CAP ? CAP : t;
          } else if (cells[i + b] !== FILLED) {
            const t = cntF[(i + b + 1) * s + j + 1] + c;
            cntF[(i + b + 1) * s + j + 1] = t > CAP ? CAP : t;
          }
        }
      }
    }
  }
  const total = cntF[n * s + k];
  if (!total) return 0;
  cntB[n * s + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    for (let j = k; j >= 0; j--) {
      let v = 0;
      if (cells[i] !== FILLED) v += cntB[(i + 1) * s + j];
      if (j < k) {
        const b = clue[j];
        if (i + b <= n && emptyPref[i + b] - emptyPref[i] === 0) {
          if (i + b === n) {
            if (j + 1 === k) v += 1;
          } else if (cells[i + b] !== FILLED) v += cntB[(i + b + 1) * s + j + 1];
        }
      }
      cntB[i * s + j] = v > CAP ? CAP : v;
    }
  }
  for (let i = 0; i <= n; i++) diffCnt[i] = 0;
  for (let i = 0; i < n; i++) probs[i] = 0;
  for (let j = 0; j < k; j++) {
    const b = clue[j];
    for (let st = 0; st + b <= n; st++) {
      const pre = cntF[st * s + j];
      if (!pre) continue;
      if (emptyPref[st + b] - emptyPref[st] !== 0) continue;
      const e = st + b - 1;
      let suf;
      if (e + 1 === n) {
        if (j + 1 !== k) continue;
        suf = 1;
      } else {
        if (cells[e + 1] === FILLED) continue;
        suf = cntB[(e + 2) * s + j + 1];
        if (!suf) continue;
      }
      let prod = pre * suf;
      if (prod > CAP) prod = CAP;
      diffCnt[st] += prod;
      if (diffCnt[st] > CAP) diffCnt[st] = CAP;
      diffCnt[st + b] -= prod;
    }
  }
  let run = 0;
  for (let i = 0; i < n; i++) {
    run += diffCnt[i];
    probs[i] = run > CAP ? CAP : run < 0 ? 0 : run;
  }
  return total;
}

function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

function isSolved(grid) {
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return false;
  return true;
}

// Propagate to a fixed point. seedRows/seedCols are the line indices to start
// from, or null for all lines. Returns 'ok', 'contradiction' or 'budget'.
// Sets module propSet to the number of cells set during this call.
function propagate(grid, limit, seedRows, seedCols) {
  propSet = 0;
  rowStack.length = 0;
  colStack.length = 0;
  rowInQ.fill(0);
  colInQ.fill(0);
  const enqueueRow = (r) => {
    if (!rowInQ[r]) {
      rowInQ[r] = 1;
      rowStack.push(r);
    }
  };
  const enqueueCol = (c) => {
    if (!colInQ[c]) {
      colInQ[c] = 1;
      colStack.push(c);
    }
  };
  if (seedRows) {
    for (const r of seedRows) enqueueRow(r);
    for (const c of seedCols) enqueueCol(c);
  } else {
    for (let r = 0; r < H; r++) enqueueRow(r);
    for (let c = 0; c < W; c++) enqueueCol(c);
  }
  while (rowStack.length || colStack.length) {
    if (workUsed >= limit) return 'budget';
    let isRow;
    let idx;
    if (rowStack.length) {
      idx = rowStack.pop();
      rowInQ[idx] = 0;
      isRow = true;
    } else {
      idx = colStack.pop();
      colInQ[idx] = 0;
      isRow = false;
    }
    const n = isRow ? W : H;
    const clue = isRow ? rowClues[idx] : colClues[idx];
    if (isRow) {
      const base = idx * W;
      for (let x = 0; x < W; x++) lineCells[x] = grid[base + x];
    } else {
      for (let y = 0; y < H; y++) lineCells[y] = grid[y * W + idx];
    }
    const res = solveLine(lineCells, n, clue, clue.length);
    if (res < 0) return 'contradiction';
    if (res === 0) continue;
    for (let i = 0; i < n; i++) {
      const v = forced[i];
      if (!v) continue;
      if (isRow) {
        const p = idx * W + i;
        if (grid[p] === UNKNOWN) {
          grid[p] = v;
          propSet++;
          enqueueCol(i);
        } else if (grid[p] !== v) return 'contradiction';
      } else {
        const p = i * W + idx;
        if (grid[p] === UNKNOWN) {
          grid[p] = v;
          propSet++;
          enqueueRow(i);
        } else if (grid[p] !== v) return 'contradiction';
      }
    }
  }
  return 'ok';
}

// Single-cell probing to a fixed point: for every unknown cell, try both
// values with propagation on a scratch copy; a contradiction forces the
// other value. Returns 'solved', 'ok', 'contradiction' or 'budget'. The grid
// is modified in place.
function probeAll(grid, limit) {
  for (;;) {
    let remaining = countUnknown(grid);
    if (remaining === 0) return 'solved';
    let progress = false;
    for (let p = 0; p < W * H; p++) {
      if (grid[p] !== UNKNOWN) continue;
      if (workUsed >= limit) return 'budget';
      const r = (p / W) | 0;
      const c = p % W;
      let forcedVal = 0;
      let adopted = false;
      for (let v = 1; v <= 2; v++) {
        const g2 = grid.slice();
        g2[p] = v;
        const res = propagate(g2, limit, [r], [c]);
        if (res === 'contradiction') {
          forcedVal = v === FILLED ? EMPTY : FILLED;
          break;
        }
        if (res === 'budget') return 'budget';
        if (propSet === remaining - 1) {
          grid.set(g2);
          adopted = true;
          break;
        }
      }
      if (adopted) return 'solved';
      if (forcedVal) {
        grid[p] = forcedVal;
        remaining--;
        const res = propagate(grid, limit, [r], [c]);
        if (res === 'contradiction') return 'contradiction';
        if (res === 'budget') return 'budget';
        remaining -= propSet;
        progress = true;
      }
    }
    if (!progress) return 'ok';
  }
}

// Depth-first search with MRV branching. The grid is at a fixed point on
// entry. Returns the solved grid, null for a dead end, or 'budget'.
function dfs(grid, depth, limit) {
  if (workUsed >= limit) return 'budget';
  if (isSolved(grid)) return grid;
  if (depth <= 1) {
    const pr = probeAll(grid, limit);
    if (pr === 'solved') return grid;
    if (pr === 'contradiction') return null;
    if (pr === 'budget') return 'budget';
    if (isSolved(grid)) return grid;
  }
  // MRV: the line with the fewest consistent placements.
  let bestIsRow = true;
  let bestIdx = -1;
  let bestTotal = 0;
  for (let r = 0; r < H; r++) {
    const base = r * W;
    let hasUnknown = false;
    for (let x = 0; x < W; x++) {
      lineCells[x] = grid[base + x];
      if (grid[base + x] === UNKNOWN) hasUnknown = true;
    }
    if (!hasUnknown) continue;
    const total = analyzeLine(lineCells, W, rowClues[r], rowClues[r].length);
    if (total === 0) return null;
    if (bestIdx < 0 || total < bestTotal) {
      bestIsRow = true;
      bestIdx = r;
      bestTotal = total;
    }
    if (workUsed >= limit) return 'budget';
  }
  for (let c = 0; c < W; c++) {
    let hasUnknown = false;
    for (let y = 0; y < H; y++) {
      lineCells[y] = grid[y * W + c];
      if (grid[y * W + c] === UNKNOWN) hasUnknown = true;
    }
    if (!hasUnknown) continue;
    const total = analyzeLine(lineCells, H, colClues[c], colClues[c].length);
    if (total === 0) return null;
    if (bestIdx < 0 || total < bestTotal) {
      bestIsRow = false;
      bestIdx = c;
      bestTotal = total;
    }
    if (workUsed >= limit) return 'budget';
  }
  if (bestIdx < 0) return null;
  // Re-analyse the chosen line to get fill probabilities.
  const n = bestIsRow ? W : H;
  const clue = bestIsRow ? rowClues[bestIdx] : colClues[bestIdx];
  if (bestIsRow) {
    const base = bestIdx * W;
    for (let x = 0; x < W; x++) lineCells[x] = grid[base + x];
  } else {
    for (let y = 0; y < H; y++) lineCells[y] = grid[y * W + bestIdx];
  }
  const total = analyzeLine(lineCells, n, clue, clue.length);
  if (total === 0) return null;
  // Unknown cell whose fill probability is closest to 1/2.
  let cellR = 0;
  let cellC = 0;
  let bestDiff = Infinity;
  let bestProb = 0;
  let found = false;
  for (let i = 0; i < n; i++) {
    if (lineCells[i] !== UNKNOWN) continue;
    const prob = probs[i] / total;
    const d = Math.abs(prob - 0.5);
    if (d < bestDiff) {
      bestDiff = d;
      bestProb = prob;
      found = true;
      if (bestIsRow) {
        cellR = bestIdx;
        cellC = i;
      } else {
        cellR = i;
        cellC = bestIdx;
      }
    }
  }
  if (!found) return null;
  const firstVal = bestProb >= 0.5 ? FILLED : EMPTY;
  const secondVal = firstVal === FILLED ? EMPTY : FILLED;
  for (const v of [firstVal, secondVal]) {
    const g2 = grid.slice();
    g2[cellR * W + cellC] = v;
    const res = propagate(g2, limit, [cellR], [cellC]);
    if (res === 'contradiction') continue;
    if (res === 'budget') return 'budget';
    const out = dfs(g2, depth + 1, limit);
    if (out === 'budget') return 'budget';
    if (out) return out;
  }
  return null;
}

function parseClue(s) {
  s = (s || '').trim();
  if (s === '' || s === '0') return [];
  return s.split(/\s+/).map(Number);
}

function parsePuzzle(text) {
  const lines = text.split('\n');
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const rows = [];
  const cols = [];
  for (let i = 0; i < h; i++) rows.push(parseClue(lines[1 + i]));
  for (let i = 0; i < w; i++) cols.push(parseClue(lines[1 + h + i]));
  return { W: w, H: h, rows, cols };
}

function solvePuzzle(puzzle) {
  const cells = puzzle.W * puzzle.H;
  const startWork = workUsed;
  const budget = startWork + (cells <= 2500 ? cells * 600 : 30000);
  const limit = Math.min(budget, GLOBAL_WORK_LIMIT);
  W = puzzle.W;
  H = puzzle.H;
  rowClues = puzzle.rows;
  colClues = puzzle.cols;
  const grid = new Int8Array(cells);
  let solved = null;
  const res = propagate(grid, limit, null, null);
  if (res === 'ok') {
    if (isSolved(grid)) {
      solved = grid;
    } else {
      const out = dfs(grid, 0, limit);
      if (out && out !== 'budget') solved = out;
    }
  }
  const outGrid = solved || grid;
  const lines = [];
  for (let y = 0; y < H; y++) {
    let s = '';
    for (let x = 0; x < W; x++) s += outGrid[y * W + x] === FILLED ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => ({
  id,
  ...parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')),
}));
// Smallest first, so the cheap puzzles bank their solutions before the
// global backstop can bite.
puzzles.sort((a, b) => a.W * a.H - b.W * b.H || (a.id < b.id ? -1 : 1));
initScratch(Math.max(...puzzles.map((p) => Math.max(p.W, p.H))));
for (const p of puzzles) {
  const text = solvePuzzle(p);
  mkdirSync(join(O, p.id), { recursive: true });
  writeFileSync(join(O, p.id, 'solution.txt'), text);
}
