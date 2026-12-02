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
  
  fwd: Uint8Array;
  bwd: Uint8Array;
  canEmpty: Uint8Array;
  fillMark: Int32Array;
  line: Uint8Array;
  emptyBefore: Int32Array;
  filledBefore: Int32Array;
  maxL: number;

  constructor(puzzle: Puzzle, workLimit: number) {
    this.width = puzzle.width;
    this.height = puzzle.height;
    this.rows = puzzle.rows;
    this.cols = puzzle.cols;
    this.grid = new Uint8Array(this.width * this.height);
    this.workLimit = workLimit;
    this.maxL = Math.max(this.width, this.height);
    const maxK = Math.max(...this.rows.map(r => r.length), ...this.cols.map(c => c.length));
    
    this.fwd = new Uint8Array((maxK + 1) * (this.maxL + 1));
    this.bwd = new Uint8Array((maxK + 1) * (this.maxL + 2));
    this.canEmpty = new Uint8Array(this.maxL);
    this.fillMark = new Int32Array(this.maxL + 1);
    this.line = new Uint8Array(this.maxL);
    this.emptyBefore = new Int32Array(this.maxL + 1);
    this.filledBefore = new Int32Array(this.maxL + 1);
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
    let unknownCount = 0;
    for (let i = 0; i < L; i++) {
      this.line[i] = isRow ? this.get(i, idx) : this.get(idx, i);
      if (this.line[i] === UNKNOWN) unknownCount++;
    }

    this.emptyBefore[0] = 0;
    this.filledBefore[0] = 0;
    for (let i = 0; i < L; i++) {
      this.emptyBefore[i + 1] = this.emptyBefore[i] + (this.line[i] === EMPTY ? 1 : 0);
      this.filledBefore[i + 1] = this.filledBefore[i] + (this.line[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a: number, b: number) => this.emptyBefore[b] - this.emptyBefore[a] === 0;
    const noFilled = (a: number, b: number) => this.filledBefore[b] - this.filledBefore[a] === 0;

    const W1 = L + 1;
    for (let i = 0; i <= L; i++) this.fwd[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      for (let i = 0; i <= L; i++) {
        let ok = false;
        if (i > 0) {
          ok = this.fwd[j * W1 + i - 1] === 1 && this.line[i - 1] !== FILLED;
          const s = i - len;
          if (!ok && s >= 0 && noEmpty(s, i)) {
            if (j === 1) ok = this.fwd[s] === 1;
            else ok = s >= 1 && this.line[s - 1] !== FILLED && this.fwd[(j - 1) * W1 + s - 1] === 1;
          }
        }
        this.fwd[j * W1 + i] = ok ? 1 : 0;
      }
    }
    if (this.fwd[k * W1 + L] !== 1) return false;

    const W2 = L + 2;
    for (let i = 0; i <= L; i++) this.bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      for (let i = L - 1; i >= 0; i--) {
        let ok = this.line[i] !== FILLED && this.bwd[j * W2 + i + 1] === 1;
        const e = i + len;
        if (!ok && e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = this.bwd[k * W2 + e] === 1;
          else ok = e < L && this.line[e] !== FILLED && this.bwd[(j + 1) * W2 + e + 1] === 1;
        }
        this.bwd[j * W2 + i] = ok ? 1 : 0;
      }
    }

    if (unknownCount === 0) return true;

    this.canEmpty.fill(0, 0, L);
    this.fillMark.fill(0, 0, L + 1);
    for (let c = 0; c < L; c++) {
      if (this.line[c] === FILLED) continue;
      for (let j = 0; j <= k; j++) {
        if (this.fwd[j * W1 + c] === 1 && this.bwd[j * W2 + c + 1] === 1) {
          this.canEmpty[c] = 1;
          break;
        }
      }
    }
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (!noEmpty(s, s + len)) continue;
        const left = j === 0 ? this.fwd[s] === 1 : s >= 1 && this.line[s - 1] !== FILLED && this.fwd[j * W1 + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        const right = j === k - 1 ? this.bwd[k * W2 + e] === 1 : e < L && this.line[e] !== FILLED && this.bwd[(j + 1) * W2 + e + 1] === 1;
        if (!right) continue;
        this.fillMark[s]++;
        this.fillMark[e]--;
      }
    }

    let run = 0;
    for (let c = 0; c < L; c++) {
      run += this.fillMark[c];
      const f = run > 0;
      const e = this.canEmpty[c] === 1;
      if (!f && !e) return false;
      if (this.line[c] === UNKNOWN) {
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
    // Simple propagation based search
    if (!this.grid.includes(UNKNOWN)) return true;
    const [x, y] = this.pickCell();
    const saved = new Uint8Array(this.grid);
    
    // Try both
    this.set(x, y, FILLED);
    const dr = new Uint8Array(this.height); dr[y]=1;
    const dc = new Uint8Array(this.width); dc[x]=1;
    if (this.propagate(dr, dc) && this.search()) return true;
    
    this.grid.set(saved);
    this.set(x, y, EMPTY);
    dr.fill(0); dr[y]=1; dc.fill(0); dc[x]=1;
    if (this.propagate(dr, dc) && this.search()) return true;
    
    this.grid.set(saved);
    return false;
  }

  pickCell(): [number, number] {
    let bx = -1, by = -1, min = Infinity;
    for (let y = 0; y < this.height; y++) {
      let c = 0;
      for (let x = 0; x < this.width; x++) if (this.get(x, y) === UNKNOWN) c++;
      if (c > 0 && c < min) { min = c; by = y; }
    }
    for (let x = 0; x < this.width; x++) if (this.get(x, by) === UNKNOWN) return [x, by];
    return [0, 0];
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
  for (const p of puzzles) {
    const solver = new Solver(p, 200000);
    solver.solve();
    mkdirSync(join(O, p.id), { recursive: true });
    writeFileSync(join(O, p.id, 'solution.txt'), solver.getSolution());
  }
}
main();
