import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

interface Puzzle {
  id: string;
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(id: string, text: string): Puzzle {
  const lines = text.trim().split('\n').map(l => l.trim()).filter(l => l.length > 0);
  const [width, height] = lines[0].split(/\s+/).map(Number);
  const clue = (s: string) => s === '0' ? [] : s.split(/\s+/).map(Number);
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { id, width, height, rows, cols };
}

class Solver {
  grid: Uint8Array;
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
  workLimit: number;
  workDone: number = 0;

  constructor(puzzle: Puzzle, workLimit: number) {
    this.width = puzzle.width;
    this.height = puzzle.height;
    this.rows = puzzle.rows;
    this.cols = puzzle.cols;
    this.grid = new Uint8Array(this.width * this.height);
    this.workLimit = workLimit;
  }

  get(x: number, y: number): number { return this.grid[y * this.width + x]; }
  set(x: number, y: number, v: number): void { this.grid[y * this.width + x] = v; }

  solve(): boolean {
    const dirtyRows = new Uint8Array(this.height).fill(1);
    const dirtyCols = new Uint8Array(this.width).fill(1);
    if (!this.propagate(dirtyRows, dirtyCols)) return false;
    if (!this.grid.includes(UNKNOWN)) return true;
    return this.search();
  }

  propagate(dirtyRows: Uint8Array, dirtyCols: Uint8Array): boolean {
    while (true) {
      let changed = false;
      for (let y = 0; y < this.height; y++) {
        if (dirtyRows[y]) {
          dirtyRows[y] = 0;
          if (!this.solveLine(true, y, dirtyCols)) return false;
          changed = true;
        }
      }
      for (let x = 0; x < this.width; x++) {
        if (dirtyCols[x]) {
          dirtyCols[x] = 0;
          if (!this.solveLine(false, x, dirtyRows)) return false;
          changed = true;
        }
      }
      if (!changed) break;
    }
    return true;
  }

  solveLine(isRow: boolean, idx: number, otherDirty: Uint8Array): boolean {
    if (this.workDone >= this.workLimit) return true;
    this.workDone++;

    const L = isRow ? this.width : this.height;
    const clue = isRow ? this.rows[idx] : this.cols[idx];
    const k = clue.length;
    const line = new Uint8Array(L);
    let unknownCount = 0;
    for (let i = 0; i < L; i++) {
      line[i] = isRow ? this.get(i, idx) : this.get(idx, i);
      if (line[i] === UNKNOWN) unknownCount++;
    }

    const emptyBefore = new Int32Array(L + 1);
    const filledBefore = new Int32Array(L + 1);
    for (let i = 0; i < L; i++) {
      emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
      filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a: number, b: number) => emptyBefore[b] - emptyBefore[a] === 0;
    const noFilled = (a: number, b: number) => filledBefore[b] - filledBefore[a] === 0;

    const W1 = L + 1;
    const fwd = new Uint8Array((k + 1) * W1);
    for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      for (let i = 1; i <= L; i++) {
        let ok = fwd[j * W1 + i - 1] === 1 && line[i - 1] !== FILLED;
        const s = i - len;
        if (!ok && s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwd[s] === 1;
          else ok = s >= 1 && line[s - 1] !== FILLED && fwd[(j - 1) * W1 + s - 1] === 1;
        }
        fwd[j * W1 + i] = ok ? 1 : 0;
      }
    }
    if (fwd[k * W1 + L] !== 1) return false;

    const W2 = L + 2;
    const bwd = new Uint8Array((k + 1) * W2);
    for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      for (let i = L - 1; i >= 0; i--) {
        let ok = line[i] !== FILLED && bwd[j * W2 + i + 1] === 1;
        const e = i + len;
        if (!ok && e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * W2 + e] === 1;
          else ok = e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
        }
        bwd[j * W2 + i] = ok ? 1 : 0;
      }
    }

    if (unknownCount === 0) return true;

    const canEmpty = new Uint8Array(L);
    const fillMark = new Int32Array(L + 1);
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) continue;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
          canEmpty[c] = 1;
          break;
        }
      }
    }
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (!noEmpty(s, s + len)) continue;
        const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
        if (!right) continue;
        fillMark[s]++;
        fillMark[e]--;
      }
    }

    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillMark[c];
      const f = run > 0;
      const e = canEmpty[c] === 1;
      if (!f && !e) return false;
      if (line[c] === UNKNOWN) {
        if (f && !e) {
          if (isRow) this.set(c, idx, FILLED); else this.set(idx, c, FILLED);
          otherDirty[c] = 1;
        } else if (!f && e) {
          if (isRow) this.set(c, idx, EMPTY); else this.set(idx, c, EMPTY);
          otherDirty[c] = 1;
        }
      }
    }
    return true;
  }

  search(): boolean {
    if (this.workDone >= this.workLimit) return false;
    const cell = this.pickCell();
    if (!cell) return true;
    const [x, y] = cell;

    // Probing: try both values. If one leads to contradiction, fix the other.
    const saved = new Uint8Array(this.grid);
    
    // Try FILLED
    this.set(x, y, FILLED);
    let dirtyRows = new Uint8Array(this.height);
    let dirtyCols = new Uint8Array(this.width);
    dirtyRows[y] = 1; dirtyCols[x] = 1;
    const okFilled = this.propagate(dirtyRows, dirtyCols);
    const gridFilled = new Uint8Array(this.grid);

    this.grid.set(saved);
    // Try EMPTY
    this.set(x, y, EMPTY);
    dirtyRows = new Uint8Array(this.height);
    dirtyCols = new Uint8Array(this.width);
    dirtyRows[y] = 1; dirtyCols[x] = 1;
    const okEmpty = this.propagate(dirtyRows, dirtyCols);
    const gridEmpty = new Uint8Array(this.grid);

    this.grid.set(saved);

    if (!okFilled && !okEmpty) return false;
    if (!okFilled) {
      this.set(x, y, EMPTY);
      dirtyRows = new Uint8Array(this.height);
      dirtyCols = new Uint8Array(this.width);
      dirtyRows[y] = 1; dirtyCols[x] = 1;
      return this.propagate(dirtyRows, dirtyCols) && (this.grid.includes(UNKNOWN) ? this.search() : true);
    }
    if (!okEmpty) {
      this.set(x, y, FILLED);
      dirtyRows = new Uint8Array(this.height);
      dirtyCols = new Uint8Array(this.width);
      dirtyRows[y] = 1; dirtyCols[x] = 1;
      return this.propagate(dirtyRows, dirtyCols) && (this.grid.includes(UNKNOWN) ? this.search() : true);
    }

    // Branching: try FILLED first
    this.grid.set(gridFilled);
    if (!this.grid.includes(UNKNOWN) || this.search()) return true;

    // Then EMPTY
    this.grid.set(saved);
    this.grid.set(gridEmpty);
    if (!this.grid.includes(UNKNOWN) || this.search()) return true;

    this.grid.set(saved);
    return false;
  }

  pickCell(): [number, number] | null {
    const rowUnknown = new Int32Array(this.height);
    const colUnknown = new Int32Array(this.width);
    for (let y = 0; y < this.height; y++) {
      for (let x = 0; x < this.width; x++) {
        if (this.get(x, y) === UNKNOWN) {
          rowUnknown[y]++;
          colUnknown[x]++;
        }
      }
    }
    let bestX = -1, bestY = -1, minScore = Infinity;
    for (let y = 0; y < this.height; y++) {
      if (rowUnknown[y] === 0) continue;
      for (let x = 0; x < this.width; x++) {
        if (this.get(x, y) === UNKNOWN) {
          const score = rowUnknown[y] + colUnknown[x];
          if (score < minScore) {
            minScore = score;
            bestX = x;
            bestY = y;
          }
        }
      }
    }
    return bestX === -1 ? null : [bestX, bestY];
  }

  getSolution(): string {
    let res = '';
    for (let y = 0; y < this.height; y++) {
      for (let x = 0; x < this.width; x++) res += (this.get(x, y) === FILLED ? '#' : '.');
      res += '\n';
    }
    return res;
  }
}

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  const puzzles = ids.map(id => parsePuzzle(id, readFileSync(join(I, id, 'puzzle.txt'), 'utf8')));
  const TOTAL_WORK = 40000000;
  const totalArea = puzzles.reduce((sum, p) => sum + p.width * p.height, 0);
  for (const p of puzzles) {
    const solver = new Solver(p, Math.max(5000000, Math.floor(TOTAL_WORK * (p.width * p.height) / totalArea)));
    solver.solve();
    mkdirSync(join(O, p.id), { recursive: true });
    writeFileSync(join(O, p.id, 'solution.txt'), solver.getSolution());
  }
}
main();
