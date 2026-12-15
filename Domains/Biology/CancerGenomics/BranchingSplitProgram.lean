/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.RealExpRAM.Structured
public import Domains.Biology.CancerGenomics.ConflictFreeRowSplitEncodings

/-!
# From a branching to its split, in time `O(kmn)`

An arithmetic program, written as a structured program `Cslib.Computability.RealExpRAM.Prog`,
that turns a branching `B` of the containment digraph of a binary `m × n` matrix `M` with `k`
distinct column supports, encoded as in `EncodesBranching`, into the `B`-split
`Matrix.branchingSplit`, a conflict-free row split of `M` with exactly `|U(B)|` rows and `|I(B)|`
distinct rows, in at most `1100 (1 + kmn)` executed instructions.

The program reads the input encoding of `EncodesOriginal` and `EncodesBranching`, keeps its
registers in cells below `64`, and lays out its tables after the input: the table `W` of the
listed vertex of each column, the marks `R` of the vertices on a branching path, and a buffer
holding the output, which it copies to cell `0` last, since the output overlaps the registers.
Every cell that the program reads is the input or was written before; the other cells of the
initial memory are arbitrary.

## Main results

* `exists_branchingSplit_program`: the program, its running time and its output.
* `spec_phaseCopy`: copying a buffer to cell `0`, shared with the program from a split to a
  branching.
-/

@[expose] public section

namespace WantedExt.Biology.ConflictFreeRowSplitsWanted

open Cslib.Computability.RealExpRAM Prog

/-! ### Instruction shorthands -/

abbrev iLit (d k : ℕ) : Prog := .op (.literal d k)
abbrev iAdd (d a b : ℕ) : Prog := .op (.add d a b)
abbrev iSub (d a b : ℕ) : Prog := .op (.sub d a b)
abbrev iMul (d a b : ℕ) : Prog := .op (.mul d a b)
abbrev iRead (d a : ℕ) : Prog := .op (.read d a)
abbrev iWrite (a b : ℕ) : Prog := .op (.write a b)

local infixr:30 " ;; " => Prog.seq

-- Word `dst` := `66 + mem r * mem 4 + mem c`, the address of entry `(mem r, mem c)` of the
-- input matrix, using word `tmp`.
abbrev matAddr (dst r c tmp : ℕ) : Prog :=
  iMul dst r 4 ;; iAdd dst dst c ;; iLit tmp 66 ;; iAdd dst dst tmp

theorem spec_matAddr {dst r c tmp : ℕ} {mem : ℕ → ℝ} {a b n : ℕ}
    (hdt : dst ≠ tmp) (hcd : c ≠ dst) (hr : mem r = a) (hn : mem 4 = n) (hc : mem c = b) :
    Spec (matAddr dst r c tmp) mem 4 (fun m' => m' dst = ((66 + a * n + b : ℕ) : ℝ) ∧
      ∀ x, ¬ (x = dst ∨ x = tmp) → m' x = mem x) := by
  refine Spec.mono ?_ (by norm_num : 1 + (1 + (1 + 1)) ≤ 4) (fun _ h => h)
  refine Spec.seq (Spec.mul (Q := fun m => m = _) rfl) fun m1 h1 => ?_
  refine Spec.seq (Spec.add (Q := fun m => m = _) rfl) fun m2 h2 => ?_
  refine Spec.seq (Spec.literal (Q := fun m => m = _) rfl) fun m3 h3 => ?_
  refine Spec.add ?_
  subst h1 h2 h3
  refine ⟨?_, ?_⟩
  · simp only [Function.update_self, Function.update_of_ne hdt, Function.update_of_ne hcd]
    rw [hr, hn, hc]
    push_cast
    ring
  · intro x hx
    push Not at hx
    simp [Function.update_of_ne hx.1, Function.update_of_ne hx.2]

/-! ### The program from a branching to its split -/

-- Word `22` := `1` if column `mem 15` of the input matrix equals its column `cols[mem 16]`,
-- else `0`.
def cmpCols : Prog :=
  iAdd 22 1 0 ;; iAdd 23 9 16 ;; iRead 24 23 ;;
  forLoop 14 6 1 (
    matAddr 25 14 15 26 ;; iRead 25 25 ;;
    matAddr 27 14 24 26 ;; iRead 27 27 ;;
    Prog.ite 25 27 (Prog.ite 27 25 Prog.skip (iAdd 22 0 0)) (iAdd 22 0 0))

-- `W[j]` := the index of the listed column with the support of column `j`.
def phaseW : Prog :=
  forLoop 15 7 1 (
    forLoop 16 8 1 (
      cmpCols ;;
      Prog.ite 1 22 (iAdd 23 11 15 ;; iWrite 23 16) Prog.skip))

-- Word `29` := entry `(mem 14, cols[mem 13])` of the input matrix.
def memberV : Prog :=
  iAdd 24 9 13 ;; iRead 24 24 ;; matAddr 29 14 24 26 ;; iRead 29 29

-- Word `22` := `1` if row `mem 14` lies in the support of some listed vertex `u` whose parent
-- pointer is `mem 13 + 1`, else `0`.
def uncovTest : Prog :=
  iAdd 22 0 0 ;; iAdd 28 13 1 ;;
  forLoop 16 8 1 (
    iAdd 23 10 16 ;; iRead 23 23 ;;
    Prog.ite 23 28 (Prog.ite 28 23 (
        iAdd 24 9 16 ;; iRead 24 24 ;;
        matAddr 25 14 24 26 ;; iRead 25 25 ;;
        Prog.ite 1 25 (iAdd 22 1 0) Prog.skip) Prog.skip) Prog.skip)

-- Word `17` := the number of uncovered pairs.
def phaseCount : Prog :=
  iAdd 17 0 0 ;;
  forLoop 13 8 1 (
    forLoop 14 6 1 (
      memberV ;;
      Prog.ite 1 29 (uncovTest ;; Prog.ite 22 0 (iAdd 17 17 1) Prog.skip) Prog.skip))

-- Word `30` := the output length `L`, word `19` := `L - 1`, word `2` := the buffer address.
def setL : Prog :=
  iMul 30 17 4 ;; iAdd 30 30 17 ;; iAdd 30 30 1 ;; iSub 19 30 1 ;; iAdd 2 12 5 ;; iAdd 2 2 30

-- `R[u]` := `1` if vertex `u` is on the branching path from vertex `mem 13`, else `0`.
def reach : Prog :=
  forLoop 16 8 1 (iAdd 23 12 16 ;; iWrite 23 0) ;;
  iAdd 31 13 0 ;; iAdd 23 12 31 ;; iWrite 23 1 ;; iAdd 23 10 31 ;; iRead 32 23 ;;
  Prog.loop 1 32 (
    iSub 31 32 1 ;; iAdd 23 12 31 ;; iWrite 23 1 ;; iAdd 23 10 31 ;; iRead 32 23)

-- Writes row `mem 18` of the split into the buffer, with its row of the input matrix.
def emitRow : Prog :=
  forLoop 15 7 1 (
    iAdd 23 11 15 ;; iRead 23 23 ;; iAdd 23 12 23 ;; iRead 24 23 ;;
    iMul 25 18 4 ;; iAdd 25 25 15 ;; iAdd 25 25 2 ;; iAdd 25 25 1 ;; iWrite 25 24) ;;
  iMul 25 17 4 ;; iAdd 25 25 18 ;; iAdd 25 25 2 ;; iAdd 25 25 1 ;; iWrite 25 14 ;;
  iAdd 18 18 1

-- Writes the split into the buffer.
def phaseEmit : Prog :=
  iAdd 18 0 0 ;;
  forLoop 13 8 1 (
    reach ;;
    forLoop 14 6 1 (
      memberV ;;
      Prog.ite 1 29 (uncovTest ;; Prog.ite 22 0 emitRow Prog.skip) Prog.skip)) ;;
  iWrite 2 17

-- Cell `t` := cell `t + mem 2`, using word `0`.
def copyCell (t : ℕ) : Prog := iLit 0 t ;; iAdd 0 0 2 ;; iRead t 0

-- Copies cells `t + mem 2` to cells `t` for the listed `t`.
def copyCells : List ℕ → Prog
  | [] => Prog.skip
  | t :: ts => copyCell t ;; copyCells ts

-- Cells `0, …, 63` := cells `mem 2, …, mem 2 + 63`.
def copyLow : Prog :=
  copyCells ((List.range 61).reverse.map (· + 3)) ;;
  iLit 0 0 ;; iAdd 0 0 2 ;; iLit 1 1 ;; iAdd 1 1 2 ;; iSub 2 1 0 ;; iAdd 2 2 1 ;;
  iRead 2 2 ;; iRead 1 1 ;; iRead 0 0

-- Copies the buffer of length `mem 19 + 1` to address `0`.
def phaseCopy : Prog :=
  iLit 21 64 ;; iAdd 20 19 0 ;;
  Prog.loop 21 20 (iAdd 23 2 20 ;; iRead 24 23 ;; iWrite 20 24 ;; iSub 20 20 1) ;;
  copyLow

-- The program for nonempty matrices.
def general1 : Prog :=
  iMul 23 3 4 ;; iLit 24 66 ;; iAdd 23 23 24 ;; iRead 5 23 ;;
  iAdd 9 23 1 ;; iAdd 10 9 5 ;; iAdd 11 10 5 ;; iAdd 12 11 4 ;;
  iSub 6 3 1 ;; iSub 7 4 1 ;; iSub 8 5 1 ;;
  phaseW ;; phaseCount ;; setL ;; phaseEmit ;; phaseCopy

-- **From a branching to its split.**
def prog1 : Prog :=
  iLit 0 0 ;; iLit 1 1 ;; iLit 23 64 ;; iRead 3 23 ;; iLit 23 65 ;; iRead 4 23 ;;
  Prog.ite 1 3 (Prog.ite 1 4 general1 Prog.skip) Prog.skip

/-! ### Proof helpers -/

theorem Spec.seq_eq {p q : Prog} {mem m₁ : ℕ → ℝ} {C₁ C₂ : ℕ} {R : (ℕ → ℝ) → Prop}
    (hp : Spec p mem C₁ (· = m₁)) (hq : Spec q m₁ C₂ R) : Spec (Prog.seq p q) mem (C₁ + C₂) R :=
  Spec.seq hp fun _ h => h ▸ hq

theorem Spec.add' (d a b : ℕ) (mem : ℕ → ℝ) :
    Spec (iAdd d a b) mem 1 (· = Function.update mem d (mem a + mem b)) := Spec.add rfl

theorem Spec.sub' (d a b : ℕ) (mem : ℕ → ℝ) :
    Spec (iSub d a b) mem 1 (· = Function.update mem d (mem a - mem b)) := Spec.sub rfl

theorem Spec.mul' (d a b : ℕ) (mem : ℕ → ℝ) :
    Spec (iMul d a b) mem 1 (· = Function.update mem d (mem a * mem b)) := Spec.mul rfl

theorem Spec.lit' (d k : ℕ) (mem : ℕ → ℝ) :
    Spec (iLit d k) mem 1 (· = Function.update mem d k) := Spec.literal rfl

theorem Spec.read' {d a : ℕ} {mem : ℕ → ℝ} {n : ℕ} (ha : mem a = n) :
    Spec (iRead d a) mem 1 (· = Function.update mem d (mem n)) := Spec.read ha rfl

theorem Spec.write' {a b : ℕ} {mem : ℕ → ℝ} {n : ℕ} (ha : mem a = n) :
    Spec (iWrite a b) mem 1 (· = Function.update mem n (mem b)) := Spec.write ha rfl

-- `0`/`1` value of a Boolean.
abbrev bv (b : Bool) : ℝ := (b.toNat : ℝ)

private theorem bv_le_bv {b c : Bool} : bv b ≤ bv c ↔ (b = true → c = true) := by
  cases b <;> cases c <;> simp [bv]

theorem one_le_bv {b : Bool} : (1 : ℝ) ≤ bv b ↔ b = true := by
  cases b <;> simp [bv]

private theorem bv_le_zero {b : Bool} : bv b ≤ 0 ↔ b = false := by
  cases b <;> simp [bv]

/-- Input facts of the program from a branching to its split: `m`, `n`, the matrix `M`, the
number `k` of listed vertices, their representative columns and their parent pointers. -/
private structure In1 (m n k : ℕ) (M : Matrix (Fin m) (Fin n) Bool) (cols : Fin k → Fin n)
    (q : Fin k → ℕ) (inp : ℕ → ℝ) : Prop where
  hm : inp 64 = m
  hn : inp 65 = n
  hM : ∀ i j, inp (66 + i.val * n + j.val) = bv (M i j)
  hk : inp (66 + m * n) = k
  hcols : ∀ i, inp (66 + m * n + 1 + i.val) = (cols i).val
  hq : ∀ i, inp (66 + m * n + 1 + k + i.val) = q i

/-- Registers and input cells kept throughout the general part of the first program. -/
private def Base1 (m n k : ℕ) (inp mem : ℕ → ℝ) : Prop :=
  mem 0 = 0 ∧ mem 1 = 1 ∧ mem 3 = m ∧ mem 4 = n ∧ mem 5 = k ∧ mem 6 = (m : ℝ) - 1 ∧
    mem 7 = (n : ℝ) - 1 ∧ mem 8 = (k : ℝ) - 1 ∧ mem 9 = ((66 + m * n + 1 : ℕ) : ℝ) ∧
    mem 10 = ((66 + m * n + 1 + k : ℕ) : ℝ) ∧ mem 11 = ((66 + m * n + 1 + k + k : ℕ) : ℝ) ∧
    mem 12 = ((66 + m * n + 1 + k + k + n : ℕ) : ℝ) ∧
    ∀ x, 64 ≤ x → x < 66 + m * n + 1 + k + k → mem x = inp x

private theorem Base1.of_eq {m n k : ℕ} {inp mem mem' : ℕ → ℝ} (h : Base1 m n k inp mem)
    (he : ∀ x, (x ≤ 12 ∧ x ≠ 2) ∨ (64 ≤ x ∧ x < 66 + m * n + 1 + k + k) → mem' x = mem x) :
    Base1 m n k inp mem' := by
  obtain ⟨h0, h1, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hx⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro x hx1 hx2; rw [he x (Or.inr ⟨hx1, hx2⟩)]; exact hx x hx1 hx2)
    | (rw [he _ (Or.inl (by norm_num))]; assumption)

private theorem In1.matEntry {m n k : ℕ} {M : Matrix (Fin m) (Fin n) Bool} {cols : Fin k → Fin n}
    {q : Fin k → ℕ} {inp mem : ℕ → ℝ} (hin : In1 m n k M cols q inp)
    (hb : Base1 m n k inp mem) (r : Fin m) (c : Fin n) :
    mem (66 + r.val * n + c.val) = bv (M r c) := by
  rw [hb.2.2.2.2.2.2.2.2.2.2.2.2 _ (by omega) ?_, hin.hM]
  have : r.val * n + c.val < m * n := by
    have := r.isLt; have := c.isLt
    calc r.val * n + c.val < r.val * n + n := by omega
      _ = (r.val + 1) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem In1.colsEntry {m n k : ℕ} {M : Matrix (Fin m) (Fin n) Bool} {cols : Fin k → Fin n}
    {q : Fin k → ℕ} {inp mem : ℕ → ℝ} (hin : In1 m n k M cols q inp)
    (hb : Base1 m n k inp mem) (i : Fin k) :
    mem (66 + m * n + 1 + i.val) = (cols i).val := by
  rw [hb.2.2.2.2.2.2.2.2.2.2.2.2 _ (by omega) (by have := i.isLt; omega), hin.hcols]

private theorem In1.qEntry {m n k : ℕ} {M : Matrix (Fin m) (Fin n) Bool} {cols : Fin k → Fin n}
    {q : Fin k → ℕ} {inp mem : ℕ → ℝ} (hin : In1 m n k M cols q inp)
    (hb : Base1 m n k inp mem) (i : Fin k) :
    mem (66 + m * n + 1 + k + i.val) = q i := by
  rw [hb.2.2.2.2.2.2.2.2.2.2.2.2 _ (by omega) (by have := i.isLt; omega), hin.hq]

-- Frame of registers: every cell outside the listed ones keeps its value.
abbrev Keeps (S : ℕ → Prop) (mem mem' : ℕ → ℝ) : Prop := ∀ x, ¬ S x → mem' x = mem x

private theorem spec_cmpCols {m n k : ℕ} {M : Matrix (Fin m) (Fin n) Bool} {cols : Fin k → Fin n}
    {q : Fin k → ℕ} {inp mem : ℕ → ℝ} (hin : In1 m n k M cols q inp)
    (hb : Base1 m n k inp mem) {j : Fin n} {i : Fin k} (hj : mem 15 = j) (hi : mem 16 = i) :
    Spec cmpCols mem (m * 18 + 5) (fun m' =>
      m' 22 = (if ∀ r, M r j = M r (cols i) then 1 else 0) ∧
      Keeps (fun x => x = 14 ∨ (22 ≤ x ∧ x ≤ 27)) mem m') := by
  have h0 := hb.1; have h1 := hb.2.1; have h4 := hb.2.2.2.1
  have h6 := hb.2.2.2.2.2.1; have h9 := hb.2.2.2.2.2.2.2.2.1
  refine Spec.mono ?_ (by omega : 1 + (1 + (1 + (m * (15 + 3) + 2))) ≤ m * 18 + 5) (fun _ h => h)
  refine Spec.seq (Spec.add' 22 1 0 mem) fun m₁ e₁ => ?_
  refine Spec.seq (Spec.add' 23 9 16 _) fun m₂ e₂ => ?_
  have h23 : m₂ 23 = ((66 + m * n + 1 + i.val : ℕ) : ℝ) := by
    rw [e₂, e₁]; simp [h9, hi]
  refine Spec.seq (Spec.read' h23) fun m₃ e₃ => ?_
  have hm₃k : Keeps (fun x => x = 14 ∨ (22 ≤ x ∧ x ≤ 27)) mem m₃ := by
    intro x hx
    rw [e₃, e₂, e₁, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hm₃24 : m₃ 24 = (cols i).val := by
    rw [e₃, Function.update_self, e₂, e₁, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact hin.colsEntry hb i
  have hm₃22 : m₃ 22 = 1 := by
    rw [e₃, e₂, e₁]; simp [h0, h1]
  let S : ℕ → Prop := fun x => x = 14 ∨ (22 ≤ x ∧ x ≤ 27)
  let I : ℕ → (ℕ → ℝ) → Prop := fun t mm =>
    mm 22 = (if ∀ r : Fin m, r.val < t → M r j = M r (cols i) then 1 else 0) ∧
      mm 24 = (cols i).val ∧ Keeps S mem mm
  refine (Spec.forLoop (i := 14) (lim := 6) (one := 1) m 15 I (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_).mono le_rfl ?_
  · intro t ht mm hI hmt hml hmo
    obtain ⟨hI22, hI24, hIk⟩ := hI
    have hbm : Base1 m n k inp mm := hb.of_eq fun x hx => hIk x (by omega)
    let tm : Fin m := ⟨t, ht⟩
    refine Spec.mono ?_ (by omega : 4 + (1 + (4 + (1 + (max (max 0 1 + 2) 1 + 2)))) ≤ 15)
      (fun _ h => h)
    refine Spec.seq (spec_matAddr (a := t) (b := j) (n := n) (by omega) (by omega)
      hmt (by rw [hIk 4 (by omega)]; exact h4) (by rw [hIk 15 (by omega)]; exact hj))
      fun mm₁ ⟨h1a, h1k⟩ => ?_
    refine Spec.seq (Spec.read' h1a) fun mm₂ e₂ => ?_
    have hv25 : mm₂ 25 = bv (M tm j) := by
      rw [e₂, Function.update_self, h1k _ (by omega)]
      exact hin.matEntry hbm tm j
    have hm₂14 : mm₂ 14 = t := by
      rw [e₂, Function.update_of_ne (by omega), h1k _ (by omega)]; exact hmt
    have hm₂24 : mm₂ 24 = (cols i).val := by
      rw [e₂, Function.update_of_ne (by omega), h1k _ (by omega)]; exact hI24
    have hm₂4 : mm₂ 4 = n := by
      rw [e₂, Function.update_of_ne (by omega), h1k _ (by omega), hIk 4 (by omega)]
      exact h4
    refine Spec.seq (spec_matAddr (a := t) (b := cols i) (n := n) (by omega) (by omega)
      hm₂14 hm₂4 hm₂24) fun mm₃ ⟨h3a, h3k⟩ => ?_
    refine Spec.seq (Spec.read' h3a) fun mm₄ e₄ => ?_
    have hv27 : mm₄ 27 = bv (M tm (cols i)) := by
      rw [e₄, Function.update_self, h3k _ (by omega), e₂, Function.update_of_ne (by omega),
        h1k _ (by omega)]
      exact hin.matEntry hbm tm (cols i)
    have hv25' : mm₄ 25 = bv (M tm j) := by
      rw [e₄, Function.update_of_ne (by omega), h3k _ (by omega)]; exact hv25
    have hkeep : ∀ x, ¬ (x = 25 ∨ x = 26 ∨ x = 27) → mm₄ x = mm x := by
      intro x hx
      rw [e₄, Function.update_of_ne (by omega), h3k _ (by omega), e₂,
        Function.update_of_ne (by omega), h1k _ (by omega)]
    -- the conclusion, for a final memory `mf` agreeing with `mm₄` except possibly at `22`
    have fin : ∀ mf : ℕ → ℝ, (∀ x, x ≠ 22 → mf x = mm₄ x) →
        mf 22 = (if ∀ r : Fin m, r.val < t + 1 → M r j = M r (cols i) then 1 else 0) →
        mf 14 = t ∧ mf 6 = (m : ℝ) - 1 ∧ mf 1 = 1 ∧
          I (t + 1) (Function.update mf 14 ((t : ℝ) + 1)) := by
      intro mf hmf h22
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hmf 14 (by omega), hkeep 14 (by omega)]; exact hmt
      · rw [hmf 6 (by omega), hkeep 6 (by omega)]; exact hml
      · rw [hmf 1 (by omega), hkeep 1 (by omega)]; exact hmo
      · rw [Function.update_of_ne (by omega)]; exact h22
      · rw [Function.update_of_ne (by omega), hmf 24 (by omega), hkeep 24 (by omega)]
        exact hI24
      · intro x hx
        simp only [S, not_or, not_and, not_le] at hx
        rw [Function.update_of_ne hx.1, hmf x (by omega), hkeep x (by omega)]
        exact hIk x (by simp only [S]; omega)
    have hstep : (∀ r : Fin m, r.val < t + 1 → M r j = M r (cols i)) ↔
        ((∀ r : Fin m, r.val < t → M r j = M r (cols i)) ∧ M tm j = M tm (cols i)) := by
      constructor
      · intro h; exact ⟨fun r hr => h r (by omega), h tm (by simp [tm])⟩
      · intro ⟨h, h'⟩ r hr
        rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | hr
        · exact h r hr
        · have : r = tm := Fin.ext hr
          subst this; exact h'
    have h22old : mm₄ 22 = (if ∀ r : Fin m, r.val < t → M r j = M r (cols i) then 1 else 0) := by
      rw [hkeep 22 (by omega)]; exact hI22
    refine Spec.ite (fun hle => Spec.ite (fun hle' => Spec.skip ?_) (fun hlt => Spec.add ?_))
      (fun hlt => Spec.add ?_)
    · apply fin mm₄ (fun _ _ => rfl)
      rw [hv25', hv27, bv_le_bv] at hle hle'
      have heq : M tm j = M tm (cols i) := Bool.eq_iff_iff.mpr ⟨hle, hle'⟩
      have hiff : (∀ r : Fin m, r.val < t + 1 → M r j = M r (cols i)) ↔
          (∀ r : Fin m, r.val < t → M r j = M r (cols i)) := by
        rw [hstep]; exact ⟨fun h => h.1, fun h => ⟨h, heq⟩⟩
      rw [h22old]
      simp only [hiff]
    · apply fin _ (fun x hx => Function.update_of_ne hx _ _)
      rw [hv25', hv27, bv_le_bv] at hle hlt
      have hne : ¬ M tm j = M tm (cols i) := fun h => hlt fun hc => h ▸ hc
      rw [Function.update_self, hkeep 0 (by omega), hIk 0 (by omega), h0]
      split_ifs with hc
      · exact absurd (hstep.1 hc).2 hne
      · norm_num
    · apply fin _ (fun x hx => Function.update_of_ne hx _ _)
      rw [hv25', hv27, bv_le_bv] at hlt
      have hne : ¬ M tm j = M tm (cols i) := fun h => hlt fun hb => h ▸ hb
      rw [Function.update_self, hkeep 0 (by omega), hIk 0 (by omega), h0]
      split_ifs with hc
      · exact absurd (hstep.1 hc).2 hne
      · norm_num
  · rw [hm₃k 6 (by omega)]; exact h6
  · rw [hm₃k 1 (by omega)]; exact h1
  · refine ⟨?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), hm₃22]; simp
    · rw [Function.update_of_ne (by omega)]; exact hm₃24
    · intro x hx
      simp only [S, not_or, not_and, not_le] at hx
      rw [Function.update_of_ne hx.1]; exact hm₃k x (by omega)
  · intro mm ⟨⟨h22, _, hk⟩, _⟩
    refine ⟨?_, hk⟩
    rw [h22]
    simp only [Fin.is_lt, forall_true_left]

private theorem spec_phaseW {m n k : ℕ} {M : Matrix (Fin m) (Fin n) Bool} {cols : Fin k → Fin n}
    {q : Fin k → ℕ} {inp mem : ℕ → ℝ} (hin : In1 m n k M cols q inp)
    (hb : Base1 m n k inp mem) (w : Fin n → Fin k)
    (hw : ∀ j i, (∀ r, M r j = M r (cols i)) ↔ i = w j) :
    Spec phaseW mem (n * (k * (m * 18 + 15) + 5) + 2) (fun m' =>
      Base1 m n k inp m' ∧
      (∀ j : Fin n, m' (66 + m * n + 1 + k + k + j.val) = (w j).val) ∧
      Keeps (fun x => (13 ≤ x ∧ x ≤ 31) ∨
        (66 + m * n + 1 + k + k ≤ x ∧ x < 66 + m * n + 1 + k + k + n)) mem m') := by
  have h1 := hb.2.1; have h7 := hb.2.2.2.2.2.2.1; have h8 := hb.2.2.2.2.2.2.2.1
  have h11 := hb.2.2.2.2.2.2.2.2.2.2.1
  set Wb := 66 + m * n + 1 + k + k with hWb
  let S : ℕ → Prop := fun x => (13 ≤ x ∧ x ≤ 31) ∨ (Wb ≤ x ∧ x < Wb + n)
  let J : ℕ → (ℕ → ℝ) → Prop := fun t mm =>
    Base1 m n k inp mm ∧ (∀ j : Fin n, j.val < t → mm (Wb + j.val) = (w j).val) ∧ Keeps S mem mm
  refine (Spec.forLoop (i := 15) (lim := 7) (one := 1) n (k * (m * 18 + 15) + 2) J
    (by norm_num) (by norm_num) ?_ h7 h1 ?_).mono (by nlinarith) ?_
  · intro t ht mm ⟨hbm, hJw, hJk⟩ hmt hml hmo
    let jt : Fin n := ⟨t, ht⟩
    have hbm8 := hbm.2.2.2.2.2.2.2.1
    let I : ℕ → (ℕ → ℝ) → Prop := fun u mm' =>
      Base1 m n k inp mm' ∧ (∀ j : Fin n, j.val < t → mm' (Wb + j.val) = (w j).val) ∧
        ((w jt).val < u → mm' (Wb + t) = (w jt).val) ∧ mm' 15 = t ∧
        Keeps (fun x => (13 ≤ x ∧ x ≤ 31 ∧ x ≠ 15) ∨ x = Wb + t) mm mm'
    refine (Spec.forLoop (i := 16) (lim := 8) (one := 1) k (m * 18 + 12) I
      (by norm_num) (by norm_num) ?_ hbm8 hmo ?_).mono (by nlinarith) ?_
    · intro u hu mm' ⟨hb', hIw, hIt, hI15, hIk⟩ hmu hml' hmo'
      let iu : Fin k := ⟨u, hu⟩
      refine Spec.mono ?_ (by omega : m * 18 + 5 + (max (1 + 1) 0 + 2) ≤ m * 18 + 12)
        (fun _ h => h)
      refine Spec.seq (spec_cmpCols hin hb' (j := jt) (i := iu) hI15 hmu)
        fun mm₁ ⟨h22, hk₁⟩ => ?_
      have hb₁ : Base1 m n k inp mm₁ := hb'.of_eq fun x hx => hk₁ x (by omega)
      have fin : ∀ mf : ℕ → ℝ, (∀ x, x ≠ 23 → x ≠ Wb + t → mf x = mm₁ x) →
          ((w jt).val < u + 1 → mf (Wb + t) = (w jt).val) →
          mf 16 = u ∧ mf 8 = (k : ℝ) - 1 ∧ mf 1 = 1 ∧
            I (u + 1) (Function.update mf 16 ((u : ℝ) + 1)) := by
        intro mf hmf hfw
        have e16 : mf 16 = u := by rw [hmf 16 (by omega) (by omega), hk₁ 16 (by omega)]; exact hmu
        have e8 : mf 8 = (k : ℝ) - 1 := by
          rw [hmf 8 (by omega) (by omega), hk₁ 8 (by omega)]; exact hml'
        have e1 : mf 1 = 1 := by rw [hmf 1 (by omega) (by omega), hk₁ 1 (by omega)]; exact hmo'
        refine ⟨e16, e8, e1, ?_, ?_, ?_, ?_, ?_⟩
        · refine hb₁.of_eq fun x hx => ?_
          rw [Function.update_of_ne (by omega), hmf x (by omega) (by omega)]
        · intro j hj
          rw [Function.update_of_ne (by omega), hmf _ (by omega) (by omega),
            hk₁ _ (by omega)]
          exact hIw j hj
        · intro h
          rw [Function.update_of_ne (by omega)]
          exact hfw h
        · rw [Function.update_of_ne (by omega), hmf 15 (by omega) (by omega),
            hk₁ 15 (by omega)]
          exact hI15
        · intro x hx
          simp only [not_or, not_and] at hx
          rw [Function.update_of_ne (by omega), hmf x (by omega) (by omega)]
          · rw [hk₁ x (by omega)]
            exact hIk x (by simp only [not_or, not_and]; omega)
      refine Spec.ite (fun hle => ?_) (fun hlt => Spec.skip ?_)
      · -- the listed column matches: record it
        have hm : ∀ r, M r jt = M r (cols iu) := by
          rw [h22, hb₁.2.1] at hle
          by_contra hc
          simp only [hc, ↓reduceIte] at hle
          norm_num at hle
        have hwu : iu = w jt := (hw jt iu).1 hm
        refine Spec.seq (Spec.add' 23 11 15 _) fun mm₂ e₂ => ?_
        have h23 : mm₂ 23 = ((Wb + t : ℕ) : ℝ) := by
          rw [e₂, Function.update_self, hb₁.2.2.2.2.2.2.2.2.2.2.1, hk₁ 15 (by omega), hI15]
          simp only [hWb]; push_cast; ring
        refine Spec.write' h23 |>.mono le_rfl fun mf hf => ?_
        subst hf
        apply fin
        · intro x hx hx'
          rw [Function.update_of_ne hx', e₂, Function.update_of_ne hx]
        · intro _
          rw [Function.update_self, e₂, Function.update_of_ne (by omega), hk₁ 16 (by omega),
            hmu]
          rw [← hwu]
      · apply fin mm₁ (fun _ _ _ => rfl)
        intro hlt'
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt' with h | h
        · rw [hk₁ _ (by omega)]; exact hIt h
        · exfalso
          have hm : ∀ r, M r jt = M r (cols iu) := (hw jt iu).2 (Fin.ext h.symm)
          simp [h22, hm, hb₁.2.1] at hlt
    · refine ⟨hbm.of_eq fun x hx => ?_, ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega)]
      · intro j hj
        rw [Function.update_of_ne (by omega)]; exact hJw j hj
      · intro h; omega
      · rw [Function.update_of_ne (by omega)]; exact hmt
      · intro x hx; rw [Function.update_of_ne (by omega)]
    · intro mm' ⟨⟨hb', hIw, hIt, hI15, hIk⟩, h16, h8', h1'⟩
      refine ⟨hI15, hbm.2.2.2.2.2.2.1 ▸ (by rw [hIk 7 (by omega)]), ?_, ?_⟩
      · rw [hIk 1 (by omega)]; exact hmo
      · refine ⟨?_, ?_, ?_⟩
        · exact hb'.of_eq fun x hx => by rw [Function.update_of_ne (by omega)]
        · intro j hj
          rw [Function.update_of_ne (by omega)]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
          · exact hIw j h
          · have : j = jt := Fin.ext h
            subst this
            exact hIt (w _).isLt
        · intro x hx
          simp only [S, not_or, not_and] at hx
          rw [Function.update_of_ne (by omega)]
          by_cases hxt : x = Wb + t
          · exfalso; have := hx.2; omega
          · rw [hIk x (by simp only [not_or, not_and]; omega)]
            exact hJk x (by simp only [S, not_or, not_and]; omega)
  · refine ⟨hb.of_eq fun x hx => ?_, fun j hj => absurd hj (Nat.not_lt_zero _), fun x hx => ?_⟩
    · rw [Function.update_of_ne (by omega)]
    · rw [Function.update_of_ne (by simp only [S, not_or, not_and] at hx; omega)]
  · intro mm ⟨⟨hb', hJw, hJk⟩, _, _, _⟩
    exact ⟨hb', fun j => hJw j j.isLt, hJk⟩

private theorem spec_memberV {m n k : ℕ} {M : Matrix (Fin m) (Fin n) Bool} {cols : Fin k → Fin n}
    {q : Fin k → ℕ} {inp mem : ℕ → ℝ} (hin : In1 m n k M cols q inp)
    (hb : Base1 m n k inp mem) {r : Fin m} {v : Fin k} (hr : mem 14 = r) (hv : mem 13 = v) :
    Spec memberV mem 10 (fun m' => m' 29 = bv (M r (cols v)) ∧
      Keeps (fun x => x = 24 ∨ x = 26 ∨ x = 29) mem m') := by
  have h4 := hb.2.2.2.1; have h9 := hb.2.2.2.2.2.2.2.2.1
  refine Spec.mono ?_ (by norm_num : 1 + (1 + (4 + 1)) ≤ 10) (fun _ h => h)
  refine Spec.seq (Spec.add' 24 9 13 _) fun m₁ e₁ => ?_
  have h24 : m₁ 24 = ((66 + m * n + 1 + v.val : ℕ) : ℝ) := by
    rw [e₁]; simp [h9, hv]
  refine Spec.seq (Spec.read' h24) fun m₂ e₂ => ?_
  have h24' : m₂ 24 = (cols v).val := by
    rw [e₂, Function.update_self, e₁, Function.update_of_ne (by omega)]
    exact hin.colsEntry hb v
  have hk₂ : ∀ x, x ≠ 24 → m₂ x = mem x := by
    intro x hx; rw [e₂, Function.update_of_ne hx, e₁, Function.update_of_ne hx]
  refine Spec.seq (spec_matAddr (a := r) (b := cols v) (n := n) (by norm_num) (by norm_num)
    (by rw [hk₂ 14 (by omega)]; exact hr) (by rw [hk₂ 4 (by omega)]; exact h4) h24')
    fun m₃ ⟨h3a, h3k⟩ => ?_
  refine Spec.read' h3a |>.mono le_rfl fun mf hf => ?_
  subst hf
  refine ⟨?_, ?_⟩
  · rw [Function.update_self, h3k _ (by omega), hk₂ _ (by omega)]
    exact hin.matEntry hb r (cols v)
  · intro x hx
    simp only [not_or] at hx
    rw [Function.update_of_ne hx.2.2, h3k x (by omega), hk₂ x hx.1]

/-- Row `r` lies in the support of some listed vertex whose parent pointer is `v + 1`. -/
private def Covered {m n k : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (cols : Fin k → Fin n)
    (q : Fin k → ℕ) (r : Fin m) (v : Fin k) : Prop :=
  ∃ u : Fin k, q u = v.val + 1 ∧ M r (cols u) = true

private instance {m n k : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (cols : Fin k → Fin n)
    (q : Fin k → ℕ) (r : Fin m) (v : Fin k) : Decidable (Covered M cols q r v) :=
  inferInstanceAs (Decidable (∃ u : Fin k, q u = v.val + 1 ∧ M r (cols u) = true))

private theorem spec_uncovTest {m n k : ℕ} {M : Matrix (Fin m) (Fin n) Bool} {cols : Fin k → Fin n}
    {q : Fin k → ℕ} {inp mem : ℕ → ℝ} (hin : In1 m n k M cols q inp)
    (hb : Base1 m n k inp mem) {r : Fin m} {v : Fin k} (hr : mem 14 = r) (hv : mem 13 = v) :
    Spec uncovTest mem (k * 20 + 4) (fun m' =>
      m' 22 = (if Covered M cols q r v then 1 else 0) ∧
      Keeps (fun x => x = 16 ∨ (22 ≤ x ∧ x ≤ 28)) mem m') := by
  have h0 := hb.1; have h1 := hb.2.1; have h4 := hb.2.2.2.1
  have h8 := hb.2.2.2.2.2.2.2.1; have h9 := hb.2.2.2.2.2.2.2.2.1
  have h10 := hb.2.2.2.2.2.2.2.2.2.1
  refine Spec.mono ?_ (by omega : 1 + (1 + (k * (17 + 3) + 2)) ≤ k * 20 + 4) (fun _ h => h)
  refine Spec.seq (Spec.add' 22 0 0 _) fun m₁ e₁ => ?_
  refine Spec.seq (Spec.add' 28 13 1 _) fun m₂ e₂ => ?_
  have hk₂ : ∀ x, x ≠ 22 → x ≠ 28 → m₂ x = mem x := by
    intro x hx hx'; rw [e₂, Function.update_of_ne hx', e₁, Function.update_of_ne hx]
  have h28 : m₂ 28 = (v : ℝ) + 1 := by
    rw [e₂, Function.update_self, e₁, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), hv, h1]
  have h22 : m₂ 22 = 0 := by
    rw [e₂, Function.update_of_ne (by omega), e₁, Function.update_self, h0]; norm_num
  let S : ℕ → Prop := fun x => x = 16 ∨ (22 ≤ x ∧ x ≤ 28)
  let I : ℕ → (ℕ → ℝ) → Prop := fun t mm =>
    mm 22 = (if ∃ u : Fin k, u.val < t ∧ q u = v.val + 1 ∧ M r (cols u) = true then 1 else 0) ∧
      mm 28 = (v : ℝ) + 1 ∧ Keeps S mem mm
  refine (Spec.forLoop (i := 16) (lim := 8) (one := 1) k 17 I (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_).mono le_rfl ?_
  · intro t ht mm ⟨hI22, hI28, hIk⟩ hmt hml hmo
    have hbm : Base1 m n k inp mm := hb.of_eq fun x hx => hIk x (by omega)
    let ut : Fin k := ⟨t, ht⟩
    refine Spec.mono ?_ (by omega : 1 + (1 + (max (max (1 + (1 + (4 + (1 + (max 1 0 + 2)))))
      0 + 2) 0 + 2)) ≤ 17) (fun _ h => h)
    refine Spec.seq (Spec.add' 23 10 16 _) fun mm₁ e₁ => ?_
    have h23 : mm₁ 23 = ((66 + m * n + 1 + k + t : ℕ) : ℝ) := by
      rw [e₁, Function.update_self, hIk 10 (by omega), h10, hmt]; push_cast; ring
    refine Spec.seq (Spec.read' h23) fun mm₂ e₂ => ?_
    have h23' : mm₂ 23 = q ut := by
      rw [e₂, Function.update_self, e₁, Function.update_of_ne (by omega)]
      exact hin.qEntry hbm ut
    have hk₂ : ∀ x, x ≠ 23 → mm₂ x = mm x := by
      intro x hx; rw [e₂, Function.update_of_ne hx, e₁, Function.update_of_ne hx]
    have fin : ∀ mf : ℕ → ℝ, (∀ x, ¬ (x = 22 ∨ x = 23 ∨ x = 24 ∨ x = 25 ∨ x = 26) →
          mf x = mm x) →
        mf 22 = (if ∃ u : Fin k, u.val < t + 1 ∧ q u = v.val + 1 ∧ M r (cols u) = true
          then 1 else 0) →
        mf 16 = t ∧ mf 8 = (k : ℝ) - 1 ∧ mf 1 = 1 ∧
          I (t + 1) (Function.update mf 16 ((t : ℝ) + 1)) := by
      intro mf hmf hf22
      refine ⟨by rw [hmf 16 (by omega)]; exact hmt, by rw [hmf 8 (by omega)]; exact hml,
        by rw [hmf 1 (by omega)]; exact hmo, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega)]; exact hf22
      · rw [Function.update_of_ne (by omega), hmf 28 (by omega)]; exact hI28
      · intro x hx
        simp only [S, not_or, not_and, not_le] at hx
        rw [Function.update_of_ne hx.1, hmf x (by omega)]
        exact hIk x (by simp only [S, not_or, not_and, not_le]; omega)
    have hex : (∃ u : Fin k, u.val < t + 1 ∧ q u = v.val + 1 ∧ M r (cols u) = true) ↔
        ((∃ u : Fin k, u.val < t ∧ q u = v.val + 1 ∧ M r (cols u) = true) ∨
          (q ut = v.val + 1 ∧ M r (cols ut) = true)) := by
      constructor
      · rintro ⟨u, hu, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
        · exact Or.inl ⟨u, hu, h⟩
        · have : u = ut := Fin.ext hu
          subst this; exact Or.inr h
      · rintro (⟨u, hu, h⟩ | h)
        · exact ⟨u, by omega, h⟩
        · exact ⟨ut, by simp [ut], h⟩
    have h22keep : mm₂ 22 = (if ∃ u : Fin k, u.val < t ∧ q u = v.val + 1 ∧
        M r (cols u) = true then 1 else 0) := by rw [hk₂ 22 (by omega)]; exact hI22
    have h28' : mm₂ 28 = (v : ℝ) + 1 := by rw [hk₂ 28 (by omega)]; exact hI28
    refine Spec.ite (fun hle => Spec.ite (fun hle' => ?_) (fun hlt => Spec.skip ?_))
      (fun hlt => Spec.skip ?_)
    · have hqu : q ut = v.val + 1 := by
        rw [h23', h28'] at hle hle'
        exact_mod_cast le_antisymm hle hle'
      refine Spec.seq (Spec.add' 24 9 16 _) fun mm₃ e₃ => ?_
      have h24 : mm₃ 24 = ((66 + m * n + 1 + t : ℕ) : ℝ) := by
        rw [e₃, Function.update_self, hk₂ 9 (by omega), hIk 9 (by omega), h9,
          hk₂ 16 (by omega), hmt]
        push_cast; ring
      refine Spec.seq (Spec.read' h24) fun mm₄ e₄ => ?_
      have h24' : mm₄ 24 = (cols ut).val := by
        rw [e₄, Function.update_self, e₃, Function.update_of_ne (by omega), hk₂ _ (by omega)]
        exact hin.colsEntry hbm ut
      have hk₄ : ∀ x, x ≠ 23 → x ≠ 24 → mm₄ x = mm x := by
        intro x hx hx'
        rw [e₄, Function.update_of_ne hx', e₃, Function.update_of_ne hx', hk₂ x hx]
      refine Spec.seq (spec_matAddr (a := r) (b := cols ut) (n := n) (by norm_num) (by norm_num)
        (by rw [hk₄ 14 (by omega) (by omega), hIk 14 (by omega)]; exact hr)
        (by rw [hk₄ 4 (by omega) (by omega), hIk 4 (by omega)]; exact h4) h24')
        fun mm₅ ⟨h5a, h5k⟩ => ?_
      refine Spec.seq (Spec.read' h5a) fun mm₆ e₆ => ?_
      have h25 : mm₆ 25 = bv (M r (cols ut)) := by
        rw [e₆, Function.update_self, h5k _ (by omega), hk₄ _ (by omega) (by omega)]
        exact hin.matEntry hbm r (cols ut)
      have hk₆ : ∀ x, ¬ (x = 23 ∨ x = 24 ∨ x = 25 ∨ x = 26) → mm₆ x = mm x := by
        intro x hx
        rw [e₆, Function.update_of_ne (by omega), h5k x (by omega),
          hk₄ x (by omega) (by omega)]
      refine Spec.ite (fun hle'' => Spec.add ?_) (fun hlt'' => Spec.skip ?_)
      · apply fin _ (fun x hx => by
          rw [Function.update_of_ne (by omega), hk₆ x (by omega)])
        rw [Function.update_self, hk₆ 1 (by omega), hIk 1 (by omega), h1, hk₆ 0 (by omega),
          hIk 0 (by omega), h0]
        rw [h25, hk₆ 1 (by omega), hIk 1 (by omega), h1, one_le_bv] at hle''
        have hc := hex.2 (Or.inr ⟨hqu, hle''⟩)
        simp only [hc, ↓reduceIte]
        norm_num
      · apply fin _ (fun x hx => hk₆ x (by omega))
        rw [h25, hk₆ 1 (by omega), hIk 1 (by omega), h1, one_le_bv, Bool.not_eq_true] at hlt''
        rw [hk₆ 22 (by omega), hI22]
        congr 1
        apply propext
        rw [hex]
        constructor
        · exact Or.inl
        · rintro (h | ⟨_, h⟩)
          · exact h
          · rw [hlt''] at h; exact absurd h (by simp)
    · apply fin _ (fun x hx => hk₂ x (by omega))
      rw [h22keep]
      have hne : q ut ≠ v.val + 1 := by
        intro h; rw [h23', h28'] at hlt; apply hlt; rw [h]; push_cast; exact le_rfl
      congr 1
      apply propext
      rw [hex]
      exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h'.1 hne)⟩
    · apply fin _ (fun x hx => hk₂ x (by omega))
      rw [h22keep]
      have hne : q ut ≠ v.val + 1 := by
        intro h; rw [h23', h28'] at hlt; apply hlt; rw [h]; push_cast; exact le_rfl
      congr 1
      apply propext
      rw [hex]
      exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h'.1 hne)⟩
  · rw [hk₂ 8 (by omega) (by omega)]; exact h8
  · rw [hk₂ 1 (by omega) (by omega)]; exact h1
  · refine ⟨?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), h22]
      simp
    · rw [Function.update_of_ne (by omega)]; exact h28
    · intro x hx
      simp only [S, not_or, not_and, not_le] at hx
      rw [Function.update_of_ne hx.1, hk₂ x (by omega) (by omega)]
  · intro mm ⟨⟨h22', _, hk⟩, _⟩
    refine ⟨?_, hk⟩
    rw [h22']
    congr 1
    apply propext
    exact ⟨fun ⟨u, _, h⟩ => ⟨u, h⟩, fun ⟨u, h⟩ => ⟨u, u.isLt, h⟩⟩

/-- Uncovered pair `(r, v)` of naturals: row `r` of `M` lies in the support of listed vertex
`v` but in no listed vertex whose parent pointer is `v + 1`. -/
private def uncovN {m n k : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (cols : Fin k → Fin n)
    (q : Fin k → ℕ) (r v : ℕ) : Bool :=
  if h : r < m ∧ v < k then
    decide (M ⟨r, h.1⟩ (cols ⟨v, h.2⟩) = true ∧ ¬ Covered M cols q ⟨r, h.1⟩ ⟨v, h.2⟩)
  else false

/-- The uncovered pairs `(r, v)` with `r < s`, in increasing order of `r`. -/
private def rowsOf {m n k : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (cols : Fin k → Fin n)
    (q : Fin k → ℕ) (v s : ℕ) : List (ℕ × ℕ) :=
  ((List.range s).filter (fun r => uncovN M cols q r v)).map (fun r => (r, v))

/-- The uncovered pairs `(r, v)` with `v < t`, or with `v = t` and `r < s`, in the order of
the program's loops. -/
private def pre {m n k : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (cols : Fin k → Fin n)
    (q : Fin k → ℕ) (t s : ℕ) : List (ℕ × ℕ) :=
  (List.range t).flatMap (fun v => rowsOf M cols q v m) ++ rowsOf M cols q t s

private theorem rowsOf_succ {m n k : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (cols : Fin k → Fin n)
    (q : Fin k → ℕ) (v s : ℕ) :
    rowsOf M cols q v (s + 1) =
      rowsOf M cols q v s ++ (if uncovN M cols q s v then [(s, v)] else []) := by
  unfold rowsOf
  rw [List.range_succ, List.filter_append, List.map_append]
  congr 1
  by_cases h : uncovN M cols q s v <;> simp [h]

private theorem pre_succ {m n k : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (cols : Fin k → Fin n)
    (q : Fin k → ℕ) (t s : ℕ) :
    pre M cols q t (s + 1) =
      pre M cols q t s ++ (if uncovN M cols q s t then [(s, t)] else []) := by
  unfold pre
  rw [rowsOf_succ, List.append_assoc]

private theorem pre_succ_zero {m n k : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (cols : Fin k → Fin n)
    (q : Fin k → ℕ) (t : ℕ) : pre M cols q (t + 1) 0 = pre M cols q t m := by
  unfold pre
  rw [List.range_succ, List.flatMap_append]
  simp [rowsOf]

private theorem uncovN_iff {m n k : ℕ} {M : Matrix (Fin m) (Fin n) Bool} {cols : Fin k → Fin n}
    {q : Fin k → ℕ} (r : Fin m) (v : Fin k) :
    uncovN M cols q r v = true ↔ M r (cols v) = true ∧ ¬ Covered M cols q r v := by
  simp [uncovN, r.isLt, v.isLt]

private theorem spec_phaseCount {m n k : ℕ} {M : Matrix (Fin m) (Fin n) Bool} {cols : Fin k → Fin n}
    {q : Fin k → ℕ} {inp mem : ℕ → ℝ} (hin : In1 m n k M cols q inp)
    (hb : Base1 m n k inp mem) :
    Spec phaseCount mem (k * (m * (k * 20 + 22) + 5) + 3) (fun m' =>
      m' 17 = (pre M cols q k 0).length ∧
      Keeps (fun x => 13 ≤ x ∧ x ≤ 29 ∧ x ≠ 15) mem m') := by
  have h0 := hb.1; have h1 := hb.2.1; have h6 := hb.2.2.2.2.2.1
  have h8 := hb.2.2.2.2.2.2.2.1
  let S : ℕ → Prop := fun x => 13 ≤ x ∧ x ≤ 29 ∧ x ≠ 15
  refine Spec.mono ?_ (le_of_eq (by ring) : 1 + (k * (m * (k * 20 + 22) + 2 + 3) + 2) ≤
    k * (m * (k * 20 + 22) + 5) + 3) (fun _ h => h)
  refine Spec.seq (Spec.add' 17 0 0 _) fun m₁ e₁ => ?_
  have hk₁ : ∀ x, x ≠ 17 → m₁ x = mem x := fun x hx => by
    rw [e₁, Function.update_of_ne hx]
  let J : ℕ → (ℕ → ℝ) → Prop := fun t mm =>
    mm 17 = (pre M cols q t 0).length ∧ Keeps S mem mm
  refine (Spec.forLoop (i := 13) (lim := 8) (one := 1) k (m * (k * 20 + 22) + 2) J
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_).mono le_rfl ?_
  · intro t ht mm ⟨hJ17, hJk⟩ hmt hml hmo
    let vt : Fin k := ⟨t, ht⟩
    let I : ℕ → (ℕ → ℝ) → Prop := fun s mm' =>
      mm' 17 = (pre M cols q t s).length ∧ mm' 13 = t ∧ Keeps S mem mm'
    refine (Spec.forLoop (i := 14) (lim := 6) (one := 1) m (k * 20 + 19) I
      (by norm_num) (by norm_num) ?_ ?_ ?_ ?_).mono le_rfl ?_
    · intro s hs mm' ⟨hI17, hI13, hIk⟩ hms hml' hmo'
      have hb' : Base1 m n k inp mm' := hb.of_eq fun x hx => hIk x (by omega)
      let rs : Fin m := ⟨s, hs⟩
      refine Spec.mono ?_ (by omega : 10 + (max (k * 20 + 4 + (max 1 0 + 2)) 0 + 2) ≤
        k * 20 + 19) (fun _ h => h)
      refine Spec.seq (spec_memberV hin hb' (r := rs) (v := vt) hms hI13)
        fun mm₁ ⟨h29, hk₁'⟩ => ?_
      have hb₁ : Base1 m n k inp mm₁ := hb'.of_eq fun x hx => hk₁' x (by omega)
      have fin : ∀ mf : ℕ → ℝ, (∀ x, ¬ S x → mf x = mm₁ x) → mf 13 = t → mf 14 = s →
          mf 6 = (m : ℝ) - 1 → mf 1 = 1 →
          mf 17 = (pre M cols q t (s + 1)).length →
          mf 14 = s ∧ mf 6 = (m : ℝ) - 1 ∧ mf 1 = 1 ∧
            I (s + 1) (Function.update mf 14 ((s : ℝ) + 1)) := by
        intro mf hmf e13 e14 e6 e1 e17
        refine ⟨e14, e6, e1, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by omega)]; exact e17
        · rw [Function.update_of_ne (by omega)]; exact e13
        · intro x hx
          rw [Function.update_of_ne (by simp only [S] at hx; omega), hmf x hx,
            hk₁' x (by simp only [S] at hx; omega)]
          exact hIk x hx
      have e13 : mm₁ 13 = t := by rw [hk₁' 13 (by omega)]; exact hI13
      have e14 : mm₁ 14 = s := by rw [hk₁' 14 (by omega)]; exact hms
      have e6 : mm₁ 6 = (m : ℝ) - 1 := by rw [hk₁' 6 (by omega)]; exact hml'
      have e1 : mm₁ 1 = 1 := by rw [hk₁' 1 (by omega)]; exact hmo'
      have e17 : mm₁ 17 = (pre M cols q t s).length := by rw [hk₁' 17 (by omega)]; exact hI17
      refine Spec.ite (fun hle => ?_) (fun hlt => Spec.skip ?_)
      · rw [h29, e1, one_le_bv] at hle
        refine Spec.seq (spec_uncovTest hin hb₁ (r := rs) (v := vt) e14 e13)
          fun mm₂ ⟨h22, hk₂⟩ => ?_
        have hk₂S : ∀ x, ¬ S x → mm₂ x = mm₁ x := fun x hx => hk₂ x (by simp only [S] at hx; omega)
        refine Spec.ite (fun hle' => Spec.add ?_) (fun hlt' => Spec.skip ?_)
        · have hnc : ¬ Covered M cols q rs vt := by
            intro hc
            rw [h22, hk₂ 0 (by omega), hb₁.1] at hle'
            simp only [hc, ↓reduceIte] at hle'
            norm_num at hle'
          have hu : uncovN M cols q s t = true := (uncovN_iff rs vt).2 ⟨hle, hnc⟩
          apply fin _ (fun x hx => by
            rw [Function.update_of_ne (by simp only [S] at hx; omega), hk₂S x hx])
          · rw [Function.update_of_ne (by omega), hk₂ 13 (by omega)]; exact e13
          · rw [Function.update_of_ne (by omega), hk₂ 14 (by omega)]; exact e14
          · rw [Function.update_of_ne (by omega), hk₂ 6 (by omega)]; exact e6
          · rw [Function.update_of_ne (by omega), hk₂ 1 (by omega)]; exact e1
          · rw [Function.update_self, hk₂ 17 (by omega), hk₂ 1 (by omega), e17, e1, pre_succ]
            simp [hu]
        · have hc : Covered M cols q rs vt := by
            by_contra hc
            rw [h22, hk₂ 0 (by omega), hb₁.1] at hlt'
            simp only [hc, ↓reduceIte] at hlt'
            exact hlt' le_rfl
          have hu : uncovN M cols q s t = false := by
            rw [Bool.eq_false_iff]; intro h; exact ((uncovN_iff rs vt).1 h).2 hc
          apply fin _ hk₂S
          · rw [hk₂ 13 (by omega)]; exact e13
          · rw [hk₂ 14 (by omega)]; exact e14
          · rw [hk₂ 6 (by omega)]; exact e6
          · rw [hk₂ 1 (by omega)]; exact e1
          · rw [hk₂ 17 (by omega), e17, pre_succ]
            simp [hu]
      · rw [h29, e1, one_le_bv, Bool.not_eq_true] at hlt
        have hu : uncovN M cols q s t = false := by
          rw [Bool.eq_false_iff]; intro h; rw [((uncovN_iff rs vt).1 h).1] at hlt
          exact absurd hlt (by simp)
        apply fin mm₁ (fun _ _ => rfl) e13 e14 e6 e1
        rw [e17, pre_succ]
        simp [hu]
    · rw [hJk 6 (by omega)]; exact h6
    · exact hmo
    · refine ⟨?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega)]; exact hJ17
      · rw [Function.update_of_ne (by omega)]; exact hmt
      · intro x hx; rw [Function.update_of_ne (by simp only [S] at hx; omega)]; exact hJk x hx
    · intro mm' ⟨⟨hI17, hI13, hIk⟩, _, _, _⟩
      refine ⟨hI13, ?_, ?_, ?_, ?_⟩
      · rw [hIk 8 (by omega)]; exact h8
      · rw [hIk 1 (by omega)]; exact h1
      · rw [Function.update_of_ne (by omega), hI17, pre_succ_zero]
      · intro x hx; rw [Function.update_of_ne (by simp only [S] at hx; omega)]; exact hIk x hx
  · rw [hk₁ 8 (by omega)]; exact h8
  · rw [hk₁ 1 (by omega)]; exact h1
  · refine ⟨?_, ?_⟩
    · rw [Function.update_of_ne (by omega), e₁, Function.update_self, h0]
      simp [pre, rowsOf]
    · intro x hx; rw [Function.update_of_ne (by simp only [S] at hx; omega), hk₁ x (by
        simp only [S] at hx; omega)]
  · intro mm ⟨⟨h17, hk⟩, _⟩
    exact ⟨h17, hk⟩

/-- The listed vertex that parent pointer `q u` names, if any. -/
private def nxt {k : ℕ} (q : Fin k → ℕ) (u : Fin k) : Option (Fin k) :=
  if h : 1 ≤ q u ∧ q u - 1 < k then some ⟨q u - 1, h.2⟩ else none

/-- The listed vertices met after `t` steps along the parent pointers from `v`. -/
private def walk {k : ℕ} (q : Fin k → ℕ) (v : Fin k) : ℕ → Option (Fin k)
  | 0 => some v
  | t + 1 => (walk q v t).bind (nxt q)

private theorem walk_reach {k : ℕ} {q : Fin k → ℕ} {v u : Fin k} :
    Relation.ReflTransGen (fun a b : Fin k => q a = b.val + 1) v u ↔ ∃ t, walk q v t = some u := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail b c _ hab ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t + 1, ?_⟩
      simp only [walk, ht, Option.bind_some, nxt]
      have h1 : 1 ≤ q b ∧ q b - 1 < k := ⟨by omega, by have := c.isLt; omega⟩
      rw [dite_eq_left h1]
      congr 1
      exact Fin.ext (by simp; omega)
  · rintro ⟨t, ht⟩
    induction t generalizing u with
    | zero => simp only [walk, Option.some.injEq] at ht; subst ht; exact .refl
    | succ t ih =>
      simp only [walk] at ht
      cases hw : walk q v t with
      | none => rw [hw] at ht; simp at ht
      | some a =>
        rw [hw, Option.bind_some, nxt] at ht
        split_ifs at ht with h1
        simp only [Option.some.injEq] at ht
        subst ht
        exact .tail (ih hw) (by simp; omega)

private theorem walk_bound {k : ℕ} {q : Fin k → ℕ} (φ : Fin k → ℕ)
    (hφ : ∀ u (h : 1 ≤ q u ∧ q u - 1 < k), φ u < φ ⟨q u - 1, h.2⟩)
    (v : Fin k) : ∀ t u, walk q v t = some u → φ v + t ≤ φ u := by
  intro t
  induction t with
  | zero => intro u h; simp only [walk, Option.some.injEq] at h; subst h; simp
  | succ t ih =>
    intro u h
    simp only [walk] at h
    cases hw : walk q v t with
    | none => rw [hw] at h; simp at h
    | some a =>
      rw [hw, Option.bind_some, nxt] at h
      split_ifs at h with h1
      simp only [Option.some.injEq] at h
      subst h
      have := ih a hw
      have := hφ a h1
      omega

private theorem walk_none_of_none {k : ℕ} {q : Fin k → ℕ} {v : Fin k} {t : ℕ}
    (h : walk q v t = none) : ∀ s, t ≤ s → walk q v s = none := by
  intro s hs
  induction s with
  | zero => have : t = 0 := by omega
            subst this; simp [walk] at h
  | succ s ih =>
    rcases Nat.lt_or_ge t (s + 1) with h' | h'
    · simp [walk, ih (by omega)]
    · have : t = s + 1 := by omega
      subst this; exact h

/-- Vertex `u` is met within `t` steps along the parent pointers from `v`. -/
private def MarkedUpTo {k : ℕ} (q : Fin k → ℕ) (v : Fin k) (t : ℕ) (u : Fin k) : Prop :=
  ∃ t', t' ≤ t ∧ walk q v t' = some u

private noncomputable instance {k : ℕ} (q : Fin k → ℕ) (v : Fin k) (t : ℕ) (u : Fin k) :
    Decidable (MarkedUpTo q v t u) :=
  Classical.dec _

/-- Vertex `u` is met along the parent pointers from `v`. -/
private def ReachW {k : ℕ} (q : Fin k → ℕ) (v u : Fin k) : Prop := ∃ t, walk q v t = some u

private noncomputable instance {k : ℕ} (q : Fin k → ℕ) (v u : Fin k) : Decidable (ReachW q v u) :=
  Classical.dec _

private theorem spec_reach {m n k : ℕ} {M : Matrix (Fin m) (Fin n) Bool} {cols : Fin k → Fin n}
    {q : Fin k → ℕ} {inp mem : ℕ → ℝ} (hin : In1 m n k M cols q inp)
    (hb : Base1 m n k inp mem) (hq : ∀ u, q u ≤ k) (φ : Fin k → ℕ)
    (hφ : ∀ u (h : 1 ≤ q u ∧ q u - 1 < k), φ u < φ ⟨q u - 1, h.2⟩) (hφm : ∀ u, φ u ≤ m)
    {v : Fin k} (hv : mem 13 = v) :
    Spec reach mem (k * 5 + m * 7 + 8) (fun m' =>
      (∀ u : Fin k, m' (66 + m * n + 1 + k + k + n + u.val) =
        if ReachW q v u then 1 else 0) ∧
      Keeps (fun x => x = 16 ∨ x = 23 ∨ x = 31 ∨ x = 32 ∨
        (66 + m * n + 1 + k + k + n ≤ x ∧ x < 66 + m * n + 1 + k + k + n + k)) mem m') := by
  have h0 := hb.1; have h1 := hb.2.1; have h8 := hb.2.2.2.2.2.2.2.1
  have h10 := hb.2.2.2.2.2.2.2.2.2.1; have h12 := hb.2.2.2.2.2.2.2.2.2.2.2.1
  set Rb := 66 + m * n + 1 + k + k + n with hRb
  let S : ℕ → Prop := fun x => x = 16 ∨ x = 23 ∨ x = 31 ∨ x = 32 ∨ (Rb ≤ x ∧ x < Rb + k)
  have hnone : walk q v (m + 1) = none := by
    cases h : walk q v (m + 1) with
    | none => rfl
    | some u => have := walk_bound φ hφ v (m + 1) u h; have := hφm u; omega
  have hex : ∃ N, walk q v (N + 1) = none := ⟨m, hnone⟩
  let N := Nat.find hex
  have hN : walk q v (N + 1) = none := Nat.find_spec hex
  have hNm : N ≤ m := Nat.find_min' hex hnone
  have hlt : ∀ t < N, walk q v (t + 1) ≠ none := fun t ht h => Nat.find_min hex ht h
  refine Spec.mono ?_ (by nlinarith : k * (2 + 3) + 2 + (1 + (1 + (1 + (1 + (1 +
    (N * (5 + 2) + 1)))))) ≤ k * 5 + m * 7 + 8) (fun _ h => h)
  -- clearing the marks
  let C : ℕ → (ℕ → ℝ) → Prop := fun t mm =>
    (∀ u : Fin k, u.val < t → mm (Rb + u.val) = 0) ∧ Keeps S mem mm
  refine Spec.seq (Spec.forLoop (i := 16) (lim := 8) (one := 1) k 2 C (by norm_num)
    (by norm_num) ?_ h8 h1 ?_) fun m₁ ⟨⟨hC0, hCk⟩, _, _, _⟩ => ?_
  · intro t ht mm ⟨hCz, hCk⟩ hmt hml hmo
    refine Spec.mono ?_ (by norm_num : 1 + 1 ≤ 2) (fun _ h => h)
    refine Spec.seq (Spec.add' 23 12 16 _) fun mm₁ e₁ => ?_
    have h23 : mm₁ 23 = ((Rb + t : ℕ) : ℝ) := by
      rw [e₁, Function.update_self, hCk 12 (by omega), h12, hmt]; push_cast; ring
    refine Spec.write' h23 |>.mono le_rfl fun mf hf => ?_
    subst hf
    have e : ∀ x, x ≠ 23 → x ≠ Rb + t → Function.update mm₁ (Rb + t) (mm₁ 0) x = mm x := by
      intro x hx hx2; rw [Function.update_of_ne hx2, e₁, Function.update_of_ne hx]
    refine ⟨(by rw [e 16 (by omega) (by omega)]; exact hmt),
      (by rw [e 8 (by omega) (by omega)]; exact hml),
      (by rw [e 1 (by omega) (by omega)]; exact hmo), ?_, ?_⟩
    · intro u hu
      rw [Function.update_of_ne (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
      · rw [e _ (by omega) (by omega)]; exact hCz u hu
      · rw [hu, Function.update_self, e₁, Function.update_of_ne (by omega), hCk 0 (by omega), h0]
    · intro x hx
      simp only [S, not_or, not_and, not_lt] at hx
      rw [Function.update_of_ne hx.1]
      by_cases hx2 : x = Rb + t
      · exfalso; have := hx.2.2.2.2; omega
      · rw [e x hx.2.1 hx2]; exact hCk x (by simp only [S, not_or, not_and, not_lt]; exact hx)
  · exact ⟨fun u hu => absurd hu (Nat.not_lt_zero _), fun x hx => by
      rw [Function.update_of_ne (by simp only [S] at hx; omega)]⟩
  -- the start vertex
  have hb₁ : Base1 m n k inp m₁ := hb.of_eq fun x hx => hCk x (by simp only [S]; omega)
  refine Spec.seq (Spec.add' 31 13 0 _) fun m₂ e₂ => ?_
  refine Spec.seq (Spec.add' 23 12 31 _) fun m₃ e₃ => ?_
  have h31 : m₂ 31 = v := by
    rw [e₂, Function.update_self, hCk 13 (by omega), hv, hCk 0 (by omega), h0]; ring
  have h12₂ : m₂ 12 = Rb := by
    rw [e₂, Function.update_of_ne (by omega), hCk 12 (by omega), h12]
  have h23 : m₃ 23 = ((Rb + v.val : ℕ) : ℝ) := by
    rw [e₃, Function.update_self, h12₂, h31]
    push_cast; ring
  refine Spec.seq (Spec.write' h23) fun m₄ e₄ => ?_
  refine Spec.seq (Spec.add' 23 10 31 _) fun m₅ e₅ => ?_
  have hk₄ : ∀ x, x ≠ 23 → x ≠ 31 → x ≠ Rb + v.val → m₄ x = m₁ x := by
    intro x hx hx2 hx3
    rw [e₄, Function.update_of_ne hx3, e₃, Function.update_of_ne hx, e₂,
      Function.update_of_ne hx2]
  have h31' : m₄ 31 = v := by
    rw [e₄, Function.update_of_ne (by omega), e₃, Function.update_of_ne (by omega), h31]
  have h23' : m₅ 23 = ((66 + m * n + 1 + k + v.val : ℕ) : ℝ) := by
    rw [e₅, Function.update_self, hk₄ 10 (by omega) (by omega) (by omega), hCk 10 (by omega),
      h10, h31']
    push_cast; ring
  refine Spec.seq (Spec.read' h23') fun m₆ e₆ => ?_
  -- the walk
  let I : ℕ → (ℕ → ℝ) → Prop := fun t mm => ∃ c, walk q v t = some c ∧ mm 31 = c ∧
    mm 32 = q c ∧ (∀ u : Fin k, mm (Rb + u.val) =
      if MarkedUpTo q v t u then 1 else 0) ∧ Keeps S mem mm
  have hk₆ : ∀ x, x ≠ 23 → x ≠ 31 → x ≠ 32 → x ≠ Rb + v.val → m₆ x = m₁ x := by
    intro x hx hx2 hx3 hx4
    rw [e₆, Function.update_of_ne hx3, e₅, Function.update_of_ne hx, hk₄ x hx hx2 hx4]
  have hm₆31 : m₆ 31 = v := by
    rw [e₆, Function.update_of_ne (by omega), e₅, Function.update_of_ne (by omega), h31']
  have hm₆32 : m₆ 32 = q v := by
    rw [e₆, Function.update_self, e₅, Function.update_of_ne (by omega),
      hk₄ _ (by omega) (by omega) (by omega)]
    exact hin.qEntry hb₁ v
  have hm₆R : ∀ u : Fin k, m₆ (Rb + u.val) =
      if MarkedUpTo q v 0 u then 1 else 0 := by
    intro u
    rw [e₆, Function.update_of_ne (by omega), e₅, Function.update_of_ne (by omega)]
    by_cases huv : u = v
    · subst huv
      have hc : MarkedUpTo q u 0 u := ⟨0, le_rfl, rfl⟩
      rw [e₄, Function.update_self, e₃, Function.update_of_ne (by omega), e₂,
        Function.update_of_ne (by omega), hCk 1 (by omega), h1]
      simp only [hc, ↓reduceIte]
    · have hne : Rb + u.val ≠ Rb + v.val := fun h => huv (Fin.ext (by omega))
      have hc : ¬ MarkedUpTo q v 0 u := by
        rintro ⟨t', ht', hw⟩
        have : t' = 0 := by omega
        subst this
        simp only [walk, Option.some.injEq] at hw
        exact huv hw.symm
      rw [e₄, Function.update_of_ne hne, e₃, Function.update_of_ne (by omega), e₂,
        Function.update_of_ne (by omega), hC0 u u.isLt]
      simp only [hc, ↓reduceIte]
  refine Spec.mono (Spec.loop (a := 1) (b := 32) I N 5 ?_ ?_ ⟨v, rfl, hm₆31, hm₆32, hm₆R, ?_⟩)
    le_rfl ?_
  · intro t ht mm ⟨c, hwc, h31c, h32c, hR, hk⟩
    obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1 (hlt t ht)
    have hstep : nxt q c = some c' := by rw [walk, hwc, Option.bind_some] at hc'; exact hc'
    have h1c : 1 ≤ q c ∧ q c - 1 < k := by
      by_contra h
      rw [nxt, dite_eq_right h] at hstep
      exact absurd hstep (by simp)
    have hc'v : c'.val = q c - 1 := by
      rw [nxt, dite_eq_left h1c] at hstep; simp only [Option.some.injEq] at hstep; rw [← hstep]
    refine ⟨?_, ?_⟩
    · rw [hk 1 (by simp only [S]; omega), h1, h32c]; exact_mod_cast h1c.1
    have hbm : Base1 m n k inp mm := hb.of_eq fun x hx => hk x (by simp only [S]; omega)
    refine Spec.mono ?_ (by norm_num : 1 + (1 + (1 + (1 + 1))) ≤ 5) (fun _ h => h)
    refine Spec.seq (Spec.sub' 31 32 1 _) fun mm₁ e₁ => ?_
    have h31' : mm₁ 31 = c' := by
      rw [e₁, Function.update_self, h32c, hk 1 (by simp only [S]; omega), h1, hc'v,
        Nat.cast_sub h1c.1]
      push_cast; ring
    refine Spec.seq (Spec.add' 23 12 31 _) fun mm₂ e₂ => ?_
    have h23 : mm₂ 23 = ((Rb + c'.val : ℕ) : ℝ) := by
      rw [e₂, Function.update_self, h31', e₁, Function.update_of_ne (by omega),
        hk 12 (by simp only [S]; omega), h12]
      push_cast; ring
    refine Spec.seq (Spec.write' h23) fun mm₃ e₃ => ?_
    refine Spec.seq (Spec.add' 23 10 31 _) fun mm₄ e₄ => ?_
    have h31'' : mm₃ 31 = c' := by
      rw [e₃, Function.update_of_ne (by omega), e₂, Function.update_of_ne (by omega), h31']
    have h23' : mm₄ 23 = ((66 + m * n + 1 + k + c'.val : ℕ) : ℝ) := by
      rw [e₄, Function.update_self, h31'', e₃, Function.update_of_ne (by omega), e₂,
        Function.update_of_ne (by omega), e₁, Function.update_of_ne (by omega),
        hk 10 (by simp only [S]; omega), h10]
      push_cast; ring
    refine Spec.read' h23' |>.mono le_rfl fun mf hf => ?_
    subst hf
    have hkeep : ∀ x, x ≠ 23 → x ≠ 31 → x ≠ 32 → x ≠ Rb + c'.val →
        Function.update mm₄ 32 (mm₄ (66 + m * n + 1 + k + c'.val)) x = mm x := by
      intro x hx hx2 hx3 hx4
      rw [Function.update_of_ne hx3, e₄, Function.update_of_ne hx, e₃,
        Function.update_of_ne hx4, e₂, Function.update_of_ne hx, e₁, Function.update_of_ne hx2]
    refine ⟨c', by rw [walk, hwc, Option.bind_some, hstep], ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), e₄, Function.update_of_ne (by omega), h31'']
    · rw [Function.update_self, e₄, Function.update_of_ne (by omega), e₃,
        Function.update_of_ne (by omega), e₂, Function.update_of_ne (by omega), e₁,
        Function.update_of_ne (by omega)]
      exact hin.qEntry hbm c'
    · intro u
      rw [Function.update_of_ne (by omega), e₄, Function.update_of_ne (by omega)]
      by_cases huc : u = c'
      · subst huc
        have hc : MarkedUpTo q v (t + 1) u :=
          ⟨t + 1, le_rfl, by rw [walk, hwc, Option.bind_some, hstep]⟩
        rw [e₃, Function.update_self, e₂, Function.update_of_ne (by omega), e₁,
          Function.update_of_ne (by omega), hk 1 (by simp only [S]; omega), h1]
        simp only [hc, ↓reduceIte]
      · have hne : Rb + u.val ≠ Rb + c'.val := fun h => huc (Fin.ext (by omega))
        rw [e₃, Function.update_of_ne hne, e₂, Function.update_of_ne (by omega), e₁,
          Function.update_of_ne (by omega), hR u]
        congr 1
        apply propext
        unfold MarkedUpTo
        constructor
        · rintro ⟨t', ht', hw⟩; exact ⟨t', by omega, hw⟩
        · rintro ⟨t', ht', hw⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le ht') with h | h
          · exact ⟨t', by omega, hw⟩
          · subst h
            rw [walk, hwc, Option.bind_some, hstep] at hw
            exact absurd (Option.some.inj hw).symm huc
    · intro x hx
      simp only [S, not_or, not_and, not_lt] at hx
      rw [hkeep x hx.2.1 hx.2.2.1 hx.2.2.2.1 (by have := hx.2.2.2.2; omega)]
      exact hk x (by simp only [S, not_or, not_and, not_lt]; exact hx)
  · intro mm ⟨c, hwc, _, h32c, _, hk⟩ hle
    rw [hk 1 (by simp only [S]; omega), h1, h32c] at hle
    have h' : walk q v (N + 1) = nxt q c := by rw [walk, hwc, Option.bind_some]
    have h1q : 1 ≤ q c := by exact_mod_cast hle
    have h1c : 1 ≤ q c ∧ q c - 1 < k := ⟨h1q, by have := hq c; omega⟩
    rw [hN, nxt, dite_eq_left h1c] at h'
    exact absurd h' (by simp)
  · intro x hx
    simp only [S, not_or, not_and, not_lt] at hx
    rw [hk₆ x hx.2.1 hx.2.2.1 hx.2.2.2.1 (by have := hx.2.2.2.2; omega)]
    exact hCk x (by simp only [S, not_or, not_and, not_lt]; exact hx)
  · intro mm ⟨c, _, _, _, hR, hk⟩
    refine ⟨fun u => ?_, hk⟩
    rw [hR u]
    congr 1
    apply propext
    unfold ReachW MarkedUpTo
    constructor
    · rintro ⟨t', _, hw⟩; exact ⟨t', hw⟩
    · rintro ⟨t', hw⟩
      refine ⟨t', ?_, hw⟩
      by_contra h
      rw [walk_none_of_none hN t' (by omega)] at hw
      exact absurd hw (by simp)

private theorem spec_emitRow {m n k : ℕ} {inp mem : ℕ → ℝ} (hb : Base1 m n k inp mem)
    (w : Fin n → Fin k) (ρ : Fin k → ℝ) {H CNT Q r : ℕ}
    (hW : ∀ j : Fin n, mem (66 + m * n + 1 + k + k + j.val) = (w j).val)
    (hR : ∀ u : Fin k, mem (66 + m * n + 1 + k + k + n + u.val) = ρ u)
    (hH : 66 + m * n + 1 + k + k + n + k ≤ H) (hQ : Q < CNT)
    (h2 : mem 2 = H) (h17 : mem 17 = CNT) (h18 : mem 18 = Q) (h14 : mem 14 = r) :
    Spec emitRow mem (n * 12 + 8) (fun m' =>
      (∀ j : Fin n, m' (H + 1 + Q * n + j.val) = ρ (w j)) ∧
      m' (H + 1 + CNT * n + Q) = r ∧ m' 18 = (Q : ℝ) + 1 ∧
      Keeps (fun x => x = 15 ∨ x = 18 ∨ (23 ≤ x ∧ x ≤ 25) ∨
        (H + 1 + Q * n ≤ x ∧ x < H + 1 + Q * n + n) ∨ x = H + 1 + CNT * n + Q) mem m') := by
  have h0 := hb.1; have h1 := hb.2.1; have h4 := hb.2.2.2.1; have h7 := hb.2.2.2.2.2.2.1
  have h11 := hb.2.2.2.2.2.2.2.2.2.2.1; have h12 := hb.2.2.2.2.2.2.2.2.2.2.2.1
  set Wb := 66 + m * n + 1 + k + k with hWb
  set Rb := 66 + m * n + 1 + k + k + n with hRb
  have hQn : Q * n + n ≤ CNT * n := by
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hQ); rw [Nat.succ_mul] at this; omega
  let S : ℕ → Prop := fun x => x = 15 ∨ (23 ≤ x ∧ x ≤ 25) ∨
    (H + 1 + Q * n ≤ x ∧ x < H + 1 + Q * n + n)
  let I : ℕ → (ℕ → ℝ) → Prop := fun t mm =>
    (∀ j : Fin n, j.val < t → mm (H + 1 + Q * n + j.val) = ρ (w j)) ∧ Keeps S mem mm
  refine Spec.mono ?_ (by omega : n * (9 + 3) + 2 + (1 + (1 + (1 + (1 + (1 + 1))))) ≤
    n * 12 + 8) (fun _ h => h)
  refine Spec.seq (Spec.forLoop (i := 15) (lim := 7) (one := 1) n 9 I (by norm_num)
    (by norm_num) ?_ h7 h1 ?_) fun m₁ ⟨⟨hI1, hk1⟩, _, _, _⟩ => ?_
  · intro t ht mm ⟨hIr, hIk⟩ hmt hml hmo
    let jt : Fin n := ⟨t, ht⟩
    have g : ∀ x, ¬ S x → mm x = mem x := hIk
    refine Spec.mono ?_ (by norm_num : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))
      ≤ 9) (fun _ h => h)
    refine Spec.seq (Spec.add' 23 11 15 _) fun mm₁ e₁ => ?_
    have a₁ : mm₁ 23 = ((Wb + t : ℕ) : ℝ) := by
      rw [e₁, Function.update_self, g 11 (by omega), h11, hmt]; push_cast; ring
    refine Spec.seq (Spec.read' a₁) fun mm₂ e₂ => ?_
    have a₂ : mm₂ 23 = (w jt).val := by
      rw [e₂, Function.update_self, e₁, Function.update_of_ne (by omega),
        g _ (by simp only [S]; omega)]
      exact hW jt
    refine Spec.seq (Spec.add' 23 12 23 _) fun mm₃ e₃ => ?_
    have a₃ : mm₃ 23 = ((Rb + (w jt).val : ℕ) : ℝ) := by
      rw [e₃, Function.update_self, a₂, e₂, Function.update_of_ne (by omega), e₁,
        Function.update_of_ne (by omega), g 12 (by omega), h12]
      push_cast; ring
    refine Spec.seq (Spec.read' a₃) fun mm₄ e₄ => ?_
    have a₄ : mm₄ 24 = ρ (w jt) := by
      rw [e₄, Function.update_self, e₃, Function.update_of_ne (by omega), e₂,
        Function.update_of_ne (by omega), e₁, Function.update_of_ne (by omega),
        g _ (by simp only [S]; have := (w jt).isLt; omega)]
      exact hR (w jt)
    have k₄ : ∀ x, x ≠ 23 → x ≠ 24 → mm₄ x = mm x := by
      intro x hx hx2
      rw [e₄, Function.update_of_ne hx2, e₃, Function.update_of_ne hx, e₂,
        Function.update_of_ne hx, e₁, Function.update_of_ne hx]
    refine Spec.seq (Spec.mul' 25 18 4 _) fun mm₅ e₅ => ?_
    refine Spec.seq (Spec.add' 25 25 15 _) fun mm₆ e₆ => ?_
    refine Spec.seq (Spec.add' 25 25 2 _) fun mm₇ e₇ => ?_
    refine Spec.seq (Spec.add' 25 25 1 _) fun mm₈ e₈ => ?_
    have k₇ : ∀ x, x ≠ 25 → mm₇ x = mm₄ x := by
      intro x hx
      rw [e₇, Function.update_of_ne hx, e₆, Function.update_of_ne hx, e₅,
        Function.update_of_ne hx]
    have a₈ : mm₈ 25 = ((H + 1 + Q * n + t : ℕ) : ℝ) := by
      rw [e₈, Function.update_self, e₇, Function.update_self, e₆, Function.update_self, e₅,
        Function.update_self]
      simp only [Function.update_of_ne (show (2 : ℕ) ≠ 25 by omega),
        Function.update_of_ne (show (1 : ℕ) ≠ 25 by omega),
        Function.update_of_ne (show (15 : ℕ) ≠ 25 by omega),
        
        ]
      rw [k₄ 18 (by omega) (by omega), k₄ 4 (by omega) (by omega), k₄ 15 (by omega) (by omega),
        k₄ 2 (by omega) (by omega), k₄ 1 (by omega) (by omega), g 18 (by omega),
        g 4 (by omega), g 2 (by omega), g 1 (by omega), h18, h4, h2, h1, hmt]
      push_cast; ring
    refine Spec.write' a₈ |>.mono le_rfl fun mf hf => ?_
    subst hf
    have kf : ∀ x, x ≠ 23 → x ≠ 24 → x ≠ 25 → x ≠ H + 1 + Q * n + t →
        Function.update mm₈ (H + 1 + Q * n + t) (mm₈ 24) x = mm x := by
      intro x hx hx2 hx3 hx4
      rw [Function.update_of_ne hx4, e₈, Function.update_of_ne hx3, k₇ x hx3, k₄ x hx hx2]
    refine ⟨by rw [kf 15 (by omega) (by omega) (by omega) (by omega)]; exact hmt,
      by rw [kf 7 (by omega) (by omega) (by omega) (by omega)]; exact hml,
      by rw [kf 1 (by omega) (by omega) (by omega) (by omega)]; exact hmo, ?_, ?_⟩
    · intro j hj
      rw [Function.update_of_ne (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · rw [kf _ (by omega) (by omega) (by omega) (by omega)]; exact hIr j hj
      · have : j = jt := Fin.ext hj
        subst this
        rw [Function.update_self, e₈, Function.update_of_ne (by omega), k₇ 24 (by omega)]
        exact a₄
    · intro x hx
      simp only [S, not_or, not_and, not_le, not_lt] at hx
      rw [Function.update_of_ne hx.1]
      by_cases h4' : x = H + 1 + Q * n + t
      · exfalso; have := hx.2.2 (by omega); omega
      · rw [kf x (by omega) (by omega) (by omega) h4']
        exact hIk x (by simp only [S, not_or, not_and, not_le, not_lt]; exact hx)
  · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun x hx => by
      rw [Function.update_of_ne (by simp only [S] at hx; omega)]⟩
  -- the row of the input matrix and the next row index
  have g : ∀ x, ¬ S x → m₁ x = mem x := hk1
  refine Spec.seq (Spec.mul' 25 17 4 _) fun m₂ e₂ => ?_
  refine Spec.seq (Spec.add' 25 25 18 _) fun m₃ e₃ => ?_
  refine Spec.seq (Spec.add' 25 25 2 _) fun m₄ e₄ => ?_
  refine Spec.seq (Spec.add' 25 25 1 _) fun m₅ e₅ => ?_
  have k₅ : ∀ x, x ≠ 25 → m₅ x = m₁ x := by
    intro x hx
    rw [e₅, Function.update_of_ne hx, e₄, Function.update_of_ne hx, e₃,
      Function.update_of_ne hx, e₂, Function.update_of_ne hx]
  have a₅ : m₅ 25 = ((H + 1 + CNT * n + Q : ℕ) : ℝ) := by
    rw [e₅, Function.update_self, e₄, Function.update_self, e₃, Function.update_self, e₂,
      Function.update_self]
    simp only [Function.update_of_ne (show (2 : ℕ) ≠ 25 by omega),
      Function.update_of_ne (show (1 : ℕ) ≠ 25 by omega),
      Function.update_of_ne (show (18 : ℕ) ≠ 25 by omega),
      
      ]
    rw [g 18 (by omega), g 17 (by omega), g 4 (by omega), g 2 (by omega), g 1 (by omega), h18,
      h17, h4, h2, h1]
    push_cast; ring
  refine Spec.seq (Spec.write' a₅) fun m₆ e₆ => ?_
  refine Spec.add' 18 18 1 _ |>.mono le_rfl fun mf hf => ?_
  subst hf
  have kf : ∀ x, x ≠ 18 → x ≠ 25 → x ≠ H + 1 + CNT * n + Q →
      Function.update m₆ 18 (m₆ 18 + m₆ 1) x = m₁ x := by
    intro x hx hx2 hx3
    rw [Function.update_of_ne hx, e₆, Function.update_of_ne hx3, k₅ x hx2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    rw [kf _ (by omega) (by omega) (by omega)]; exact hI1 j j.isLt
  · rw [Function.update_of_ne (by omega), e₆, Function.update_self, k₅ 14 (by omega),
      g 14 (by omega), h14]
  · rw [Function.update_self, e₆, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), k₅ 18 (by omega), k₅ 1 (by omega), g 18 (by omega),
      g 1 (by omega), h18, h1]
  · intro x hx
    simp only [not_or, not_and, not_le, not_lt] at hx
    rw [kf x hx.2.1 (by omega) hx.2.2.2.2]
    exact g x (by simp only [S, not_or, not_and, not_le, not_lt]; omega)

private theorem pre_mono_s {m n k : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (cols : Fin k → Fin n)
    (q : Fin k → ℕ) (t : ℕ) {s s' : ℕ} (h : s ≤ s') : pre M cols q t s <+: pre M cols q t s' := by
  induction s' with
  | zero => have : s = 0 := by omega
            subst this; exact List.prefix_refl _
  | succ s' ih =>
    rcases Nat.lt_or_ge s (s' + 1) with h' | h'
    · rw [pre_succ]; exact (ih (by omega)).trans (List.prefix_append _ _)
    · have : s = s' + 1 := by omega
      subst this; exact List.prefix_refl _

private theorem pre_mono_t {m n k : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (cols : Fin k → Fin n)
    (q : Fin k → ℕ) {t t' : ℕ} (h : t ≤ t') : pre M cols q t 0 <+: pre M cols q t' 0 := by
  induction t' with
  | zero => have : t = 0 := by omega
            subst this; exact List.prefix_refl _
  | succ t' ih =>
    rcases Nat.lt_or_ge t (t' + 1) with h' | h'
    · rw [pre_succ_zero]; exact (ih (by omega)).trans (pre_mono_s M cols q t' (Nat.zero_le _))
    · have : t = t' + 1 := by omega
      subst this; exact List.prefix_refl _

/-- Entry `j` of the split row written for the pair `P = (r, v)`. -/
private noncomputable def rowVal {n k : ℕ} (q : Fin k → ℕ) (w : Fin n → Fin k) (P : ℕ × ℕ)
    (j : Fin n) : ℝ :=
  if h : P.2 < k then (if ReachW q ⟨P.2, h⟩ (w j) then 1 else 0) else 0

/-- The buffer at `H` holds the rows listed in `P`, with their rows of the input matrix. -/
private def BufOK {n k : ℕ} (q : Fin k → ℕ) (w : Fin n → Fin k) (H CNT : ℕ) (P : List (ℕ × ℕ))
    (mm : ℕ → ℝ) : Prop :=
  ∀ i (hi : i < P.length), (∀ j : Fin n, mm (H + 1 + i * n + j.val) = rowVal q w P[i] j) ∧
    mm (H + 1 + CNT * n + i) = (P[i]).1

private theorem spec_phaseEmit {m n k : ℕ} {M : Matrix (Fin m) (Fin n) Bool} {cols : Fin k → Fin n}
    {q : Fin k → ℕ} {inp mem : ℕ → ℝ} (hin : In1 m n k M cols q inp)
    (hb : Base1 m n k inp mem) (hq : ∀ u, q u ≤ k) (φ : Fin k → ℕ)
    (hφ : ∀ u (h : 1 ≤ q u ∧ q u - 1 < k), φ u < φ ⟨q u - 1, h.2⟩) (hφm : ∀ u, φ u ≤ m)
    (w : Fin n → Fin k)
    (hW : ∀ j : Fin n, mem (66 + m * n + 1 + k + k + j.val) = (w j).val) {H : ℕ}
    (hH : 66 + m * n + 1 + k + k + n + k ≤ H) (h2 : mem 2 = H)
    (h17 : mem 17 = (pre M cols q k 0).length) :
    Spec phaseEmit mem (k * (k * 5 + m * 7 + 8 + (m * (k * 20 + n * 12 + 29) + 2) + 3) + 4)
      (fun m' => m' H = (pre M cols q k 0).length ∧
        BufOK q w H (pre M cols q k 0).length (pre M cols q k 0) m' ∧
        Keeps (fun x => (13 ≤ x ∧ x ≤ 32 ∧ x ≠ 17 ∧ x ≠ 19 ∧ x ≠ 20 ∧ x ≠ 21) ∨
          (66 + m * n + 1 + k + k + n ≤ x ∧ x < 66 + m * n + 1 + k + k + n + k) ∨
          (H ≤ x ∧ x < H + 1 + (pre M cols q k 0).length * n + (pre M cols q k 0).length))
          mem m') := by
  have h0 := hb.1; have h1 := hb.2.1; have h6 := hb.2.2.2.2.2.1; have h8 := hb.2.2.2.2.2.2.2.1
  set Rb := 66 + m * n + 1 + k + k + n with hRb
  set P := pre M cols q k 0 with hP
  set CNT := P.length with hCNT
  let S : ℕ → Prop := fun x => (13 ≤ x ∧ x ≤ 32 ∧ x ≠ 17 ∧ x ≠ 19 ∧ x ≠ 20 ∧ x ≠ 21) ∨
    (Rb ≤ x ∧ x < Rb + k) ∨ (H ≤ x ∧ x < H + 1 + CNT * n + CNT)
  have bufStep : ∀ (L : List (ℕ × ℕ)) (r v : ℕ) (mm mm' : ℕ → ℝ), L.length < CNT →
      BufOK q w H CNT L mm →
      (∀ j : Fin n, mm' (H + 1 + L.length * n + j.val) = rowVal q w (r, v) j) →
      mm' (H + 1 + CNT * n + L.length) = r →
      (∀ x, H ≤ x → ¬ ((H + 1 + L.length * n ≤ x ∧ x < H + 1 + L.length * n + n) ∨
        x = H + 1 + CNT * n + L.length) → mm' x = mm x) →
      BufOK q w H CNT (L ++ [(r, v)]) mm' := by
    intro L r v mm mm' hL hbuf hrow hp hk i hi
    rw [List.length_append, List.length_singleton] at hi
    have hLn : L.length * n + n ≤ CNT * n := by
      have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hL); rw [Nat.succ_mul] at this; omega
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · rw [List.getElem_append_left hi]
      have hin' : i * n + n ≤ L.length * n := by
        have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi); rw [Nat.succ_mul] at this; omega
      refine ⟨fun j => ?_, ?_⟩
      · rw [hk _ (by omega) (by have := j.isLt; omega)]; exact (hbuf i hi).1 j
      · rw [hk _ (by omega) (by have := Nat.zero_le (i * n); omega)]; exact (hbuf i hi).2
    · subst hi
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_singleton]
      exact ⟨hrow, hp⟩
  refine Spec.mono ?_ (le_of_eq (by ring) : 1 + (k * (k * 5 + m * 7 + 8 + (m * (k * 20 + n * 12 +
      26 + 3)
    + 2) + 3) + 2 + 1) ≤ k * (k * 5 + m * 7 + 8 + (m * (k * 20 + n * 12 + 29) + 2) + 3) + 4)
    (fun _ h => h)
  refine Spec.seq (Spec.add' 18 0 0 _) fun m₁ e₁ => ?_
  let J : ℕ → (ℕ → ℝ) → Prop := fun t mm =>
    mm 18 = (pre M cols q t 0).length ∧ BufOK q w H CNT (pre M cols q t 0) mm ∧ Keeps S mem mm
  have hk₁ : ∀ x, x ≠ 18 → m₁ x = mem x := fun x hx => by rw [e₁, Function.update_of_ne hx]
  refine Spec.seq (Spec.forLoop (i := 13) (lim := 8) (one := 1) k
    (k * 5 + m * 7 + 8 + (m * (k * 20 + n * 12 + 26 + 3) + 2)) J (by norm_num) (by norm_num)
    ?_ (by rw [hk₁ 8 (by omega)]; exact h8) (by rw [hk₁ 1 (by omega)]; exact h1) ?_)
    fun m₂ ⟨⟨hJ18, hJbuf, hJk⟩, _, _, _⟩ => ?_
  · intro t ht mm ⟨hJ18, hJbuf, hJk⟩ hmt hml hmo
    let vt : Fin k := ⟨t, ht⟩
    have hbm : Base1 m n k inp mm := hb.of_eq fun x hx => hJk x (by simp only [S]; omega)
    refine Spec.seq (spec_reach hin hbm hq φ hφ hφm (v := vt) hmt) fun mm₁ ⟨hR, hk₁'⟩ => ?_
    have g₁ : ∀ x, ¬ S x → mm₁ x = mem x := fun x hx => by
      rw [hk₁' x (by simp only [S] at hx; omega)]; exact hJk x hx
    let I : ℕ → (ℕ → ℝ) → Prop := fun s mm' =>
      mm' 18 = (pre M cols q t s).length ∧ BufOK q w H CNT (pre M cols q t s) mm' ∧
        (∀ u : Fin k, mm' (Rb + u.val) = if ReachW q vt u then 1 else 0) ∧ mm' 13 = t ∧
        Keeps S mem mm'
    refine Spec.forLoop (i := 14) (lim := 6) (one := 1) m (k * 20 + n * 12 + 26) I
      (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ |>.mono le_rfl ?_
    · intro s hs mm' ⟨hI18, hIbuf, hIR, hI13, hIk⟩ hms hml' hmo'
      let rs : Fin m := ⟨s, hs⟩
      have hb' : Base1 m n k inp mm' := hb.of_eq fun x hx => hIk x (by simp only [S]; omega)
      have hpre : pre M cols q t (s + 1) <+: P :=
        (pre_mono_s M cols q t (by omega : s + 1 ≤ m)).trans
          (by rw [← pre_succ_zero]; exact pre_mono_t M cols q (by omega))
      refine Spec.mono ?_ (by omega : 10 + (max (k * 20 + 4 + (max (n * 12 + 8) 0 + 2)) 0 + 2)
        ≤ k * 20 + n * 12 + 26) (fun _ h => h)
      refine Spec.seq (spec_memberV hin hb' (r := rs) (v := vt) hms hI13)
        fun mm₁' ⟨h29, hk₁''⟩ => ?_
      have hb₁ : Base1 m n k inp mm₁' := hb'.of_eq fun x hx => hk₁'' x (by omega)
      have fin : ∀ mf : ℕ → ℝ, Keeps S mem mf → (∀ u : Fin k, mf (Rb + u.val) = mm' (Rb + u.val)) →
          mf 13 = t → mf 14 = s → mf 6 = (m : ℝ) - 1 → mf 1 = 1 →
          mf 18 = (pre M cols q t (s + 1)).length → BufOK q w H CNT (pre M cols q t (s + 1)) mf →
          mf 14 = s ∧ mf 6 = (m : ℝ) - 1 ∧ mf 1 = 1 ∧
            I (s + 1) (Function.update mf 14 ((s : ℝ) + 1)) := by
        intro mf hmf hfR e13 e14 e6 e1 e18 ebuf
        refine ⟨e14, e6, e1, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by omega)]; exact e18
        · intro i hi
          obtain ⟨hr, hp⟩ := ebuf i hi
          have hlen : i < CNT := lt_of_lt_of_le hi hpre.length_le
          refine ⟨fun j => ?_, ?_⟩
          · rw [Function.update_of_ne (by omega)]; exact hr j
          · rw [Function.update_of_ne (by omega)]; exact hp
        · intro u; rw [Function.update_of_ne (by omega), hfR u]; exact hIR u
        · rw [Function.update_of_ne (by omega)]; exact e13
        · intro x hx; rw [Function.update_of_ne (by simp only [S] at hx; omega)]; exact hmf x hx
      have e13 : mm₁' 13 = t := by rw [hk₁'' 13 (by omega)]; exact hI13
      have e14 : mm₁' 14 = s := by rw [hk₁'' 14 (by omega)]; exact hms
      have e6 : mm₁' 6 = (m : ℝ) - 1 := by rw [hk₁'' 6 (by omega)]; exact hml'
      have e1 : mm₁' 1 = 1 := by rw [hk₁'' 1 (by omega)]; exact hmo'
      have e18 : mm₁' 18 = (pre M cols q t s).length := by rw [hk₁'' 18 (by omega)]; exact hI18
      have eR : ∀ u : Fin k, mm₁' (Rb + u.val) = mm' (Rb + u.val) := fun u =>
        hk₁'' _ (by omega)
      have ebuf : BufOK q w H CNT (pre M cols q t s) mm₁' := by
        intro i hi
        obtain ⟨hr, hp⟩ := hIbuf i hi
        exact ⟨fun j => by rw [hk₁'' _ (by omega)]; exact hr j,
          by rw [hk₁'' _ (by omega)]; exact hp⟩
      have ek : Keeps S mem mm₁' := fun x hx => by
        rw [hk₁'' x (by simp only [S] at hx; omega)]; exact hIk x hx
      refine Spec.ite (fun hle => ?_) (fun hlt => Spec.skip ?_)
      · rw [h29, e1, one_le_bv] at hle
        refine Spec.seq (spec_uncovTest hin hb₁ (r := rs) (v := vt) e14 e13)
          fun mm₂ ⟨h22, hk₂⟩ => ?_
        have g₂ : ∀ x, ¬ (x = 16 ∨ (22 ≤ x ∧ x ≤ 28)) → mm₂ x = mm₁' x := hk₂
        refine Spec.ite (fun hle' => ?_) (fun hlt' => Spec.skip ?_)
        · have hnc : ¬ Covered M cols q rs vt := by
            intro hc
            rw [h22, g₂ 0 (by omega), hb₁.1] at hle'
            simp only [hc, ↓reduceIte] at hle'
            norm_num at hle'
          have hu : uncovN M cols q s t = true := (uncovN_iff rs vt).2 ⟨hle, hnc⟩
          have hlenQ : (pre M cols q t s).length < CNT := by
            have := hpre.length_le
            rw [pre_succ, hu, ite_eq_left rfl, List.length_append, List.length_singleton] at this
            omega
          have hb₂ : Base1 m n k inp mm₂ := hb₁.of_eq fun x hx => g₂ x (by omega)
          refine Spec.mono (spec_emitRow hb₂ w (fun u => if ReachW q vt u then 1 else 0)
            (H := H) (CNT := CNT) (Q := (pre M cols q t s).length) (r := s)
            (fun j => by rw [g₂ _ (by omega), ek _ (by simp only [S]; omega)]; exact hW j)
            (fun u => by rw [g₂ _ (by omega), eR u]; exact hIR u) hH hlenQ
            (by rw [g₂ 2 (by omega), ek 2 (by simp only [S]; omega)]; exact h2)
            (by rw [g₂ 17 (by omega), ek 17 (by simp only [S]; omega)]; exact h17)
            (by rw [g₂ 18 (by omega)]; exact e18) (by rw [g₂ 14 (by omega)]; exact e14))
            le_rfl fun mf ⟨hrow, hp, hf18, hfk⟩ => ?_
          have gf : ∀ x, ¬ (x = 15 ∨ x = 18 ∨ (23 ≤ x ∧ x ≤ 25) ∨
              (H + 1 + (pre M cols q t s).length * n ≤ x ∧
                x < H + 1 + (pre M cols q t s).length * n + n) ∨
              x = H + 1 + CNT * n + (pre M cols q t s).length) → (x = 16 ∨ (22 ≤ x ∧ x ≤ 28)) =
              (x = 16 ∨ (22 ≤ x ∧ x ≤ 28)) → mf x = mm₂ x := fun x hx _ => hfk x hx
          have hLn : (pre M cols q t s).length * n + n ≤ CNT * n := by
            have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlenQ)
            rw [Nat.succ_mul] at this; omega
          apply fin mf
          · intro x hx
            have hx' : ¬ S x := hx
            simp only [S, not_or, not_and, not_lt] at hx
            rw [hfk x (by omega), g₂ x (by omega), ek x hx']
          · intro u
            rw [hfk _ (by omega), g₂ _ (by omega), eR u]
          · rw [hfk 13 (by omega), g₂ 13 (by omega)]; exact e13
          · rw [hfk 14 (by omega), g₂ 14 (by omega)]; exact e14
          · rw [hfk 6 (by omega), g₂ 6 (by omega)]; exact e6
          · rw [hfk 1 (by omega), g₂ 1 (by omega)]; exact e1
          · rw [hf18, pre_succ, hu, ite_eq_left rfl, List.length_append, List.length_singleton]
            push_cast; ring
          · rw [pre_succ, hu, ite_eq_left rfl]
            refine bufStep _ s t mm₂ mf hlenQ ?_ ?_ hp ?_
            · intro i hi
              obtain ⟨hr, hp'⟩ := ebuf i hi
              exact ⟨fun j => by rw [g₂ _ (by omega)]; exact hr j,
                by rw [g₂ _ (by omega)]; exact hp'⟩
            · intro j
              rw [hrow j]
              simp only [rowVal, ht, ↓reduceDIte]
              rfl
            · intro x hxH hx
              exact hfk x (by push Not at hx ⊢; omega)
        · have hc : Covered M cols q rs vt := by
            by_contra hc
            rw [h22, g₂ 0 (by omega), hb₁.1] at hlt'
            simp only [hc, ↓reduceIte] at hlt'
            exact hlt' le_rfl
          have hu : uncovN M cols q s t = false := by
            rw [Bool.eq_false_iff]; intro h; exact ((uncovN_iff rs vt).1 h).2 hc
          apply fin mm₂
          · intro x hx
            rw [g₂ x (by simp only [S] at hx; omega)]; exact ek x hx
          · intro u; rw [g₂ _ (by omega), eR u]
          · rw [g₂ 13 (by omega)]; exact e13
          · rw [g₂ 14 (by omega)]; exact e14
          · rw [g₂ 6 (by omega)]; exact e6
          · rw [g₂ 1 (by omega)]; exact e1
          · rw [g₂ 18 (by omega), e18, pre_succ]; simp [hu]
          · rw [pre_succ]
            simp only [hu, Bool.false_eq_true, ↓reduceIte, List.append_nil]
            intro i hi
            obtain ⟨hr, hp'⟩ := ebuf i hi
            exact ⟨fun j => by rw [g₂ _ (by omega)]; exact hr j,
              by rw [g₂ _ (by omega)]; exact hp'⟩
      · rw [h29, e1, one_le_bv, Bool.not_eq_true] at hlt
        have hu : uncovN M cols q s t = false := by
          rw [Bool.eq_false_iff]; intro h; rw [((uncovN_iff rs vt).1 h).1] at hlt
          exact absurd hlt (by simp)
        apply fin mm₁' ek eR e13 e14 e6 e1
        · rw [e18, pre_succ]; simp [hu]
        · rw [pre_succ]
          simp only [hu, Bool.false_eq_true, ↓reduceIte, List.append_nil]
          exact ebuf
    · rw [g₁ 6 (by simp only [S]; omega)]; exact h6
    · rw [g₁ 1 (by simp only [S]; omega)]; exact h1
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), hk₁' 18 (by omega)]; exact hJ18
      · intro i hi
        obtain ⟨hr, hp⟩ := hJbuf i hi
        have hlen : i < CNT := lt_of_lt_of_le hi (pre_mono_t M cols q (by omega : t ≤ k)).length_le
        refine ⟨fun j => ?_, ?_⟩
        · rw [Function.update_of_ne (by omega), hk₁' _ (by omega)]; exact hr j
        · rw [Function.update_of_ne (by omega), hk₁' _ (by omega)]; exact hp
      · intro u; rw [Function.update_of_ne (by omega)]; exact hR u
      · rw [Function.update_of_ne (by omega), hk₁' 13 (by omega)]; exact hmt
      · intro x hx
        rw [Function.update_of_ne (by simp only [S] at hx; omega)]; exact g₁ x hx
    · intro mm' ⟨⟨hI18, hIbuf, _, hI13, hIk⟩, _, _, _⟩
      refine ⟨hI13, by rw [hIk 8 (by simp only [S]; omega)]; exact h8,
        by rw [hIk 1 (by simp only [S]; omega)]; exact h1, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), hI18, pre_succ_zero]
      · intro i hi
        rw [pre_succ_zero] at hi
        obtain ⟨hr, hp⟩ := hIbuf i hi
        have hlen : i < CNT := lt_of_lt_of_le hi
          ((pre_mono_s M cols q t (le_refl m)).trans
            (by rw [← pre_succ_zero]; exact pre_mono_t M cols q (by omega))).length_le
        refine ⟨fun j => ?_, ?_⟩
        · rw [Function.update_of_ne (by omega)]; simp only [pre_succ_zero]; exact hr j
        · rw [Function.update_of_ne (by omega)]; simp only [pre_succ_zero]; exact hp
      · intro x hx
        rw [Function.update_of_ne (by simp only [S] at hx; omega)]; exact hIk x hx
  · refine ⟨?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), e₁, Function.update_self, h0]; simp [pre, rowsOf]
    · intro i hi; simp [pre, rowsOf] at hi
    · intro x hx
      rw [Function.update_of_ne (by simp only [S] at hx; omega), hk₁ x (by
        simp only [S] at hx; omega)]
  -- writing the row count at `H`
  refine Spec.write' (n := H) (by rw [hJk 2 (by simp only [S]; omega)]; exact h2)
    |>.mono le_rfl fun mf hf => ?_
  subst hf
  refine ⟨?_, ?_, ?_⟩
  · rw [Function.update_self, hJk 17 (by simp only [S]; omega)]; exact h17
  · intro i hi
    obtain ⟨hr, hp⟩ := hJbuf i hi
    exact ⟨fun j => by rw [Function.update_of_ne (by omega)]; exact hr j,
      by rw [Function.update_of_ne (by omega)]; exact hp⟩
  · intro x hx
    simp only [not_or, not_and, not_lt] at hx
    rw [Function.update_of_ne (by omega)]
    exact hJk x (by simp only [S, not_or, not_and, not_lt]; exact hx)

private theorem spec_copyCell {t H : ℕ} {mem : ℕ → ℝ} (ht : 3 ≤ t) (h2 : mem 2 = H) :
    Spec (copyCell t) mem 3 (fun m' => m' t = mem (H + t) ∧
      ∀ x, x ≠ 0 → x ≠ t → m' x = mem x) := by
  refine Spec.mono ?_ (by norm_num : 1 + (1 + 1) ≤ 3) (fun _ h => h)
  refine Spec.seq (Spec.lit' 0 t _) fun m₁ e₁ => ?_
  refine Spec.seq (Spec.add' 0 0 2 _) fun m₂ e₂ => ?_
  have a : m₂ 0 = ((H + t : ℕ) : ℝ) := by
    rw [e₂, Function.update_self, e₁, Function.update_self, Function.update_of_ne (by omega),
      h2]
    push_cast; ring
  refine Spec.read' a |>.mono le_rfl fun mf hf => ?_
  subst hf
  refine ⟨?_, ?_⟩
  · rw [Function.update_self, e₂, Function.update_of_ne (by omega), e₁,
      Function.update_of_ne (by omega)]
  · intro x hx hx2
    rw [Function.update_of_ne hx2, e₂, Function.update_of_ne hx, e₁, Function.update_of_ne hx]

private theorem spec_copyCells {H : ℕ} (hH : 64 ≤ H) :
    ∀ (ts : List ℕ) (mem : ℕ → ℝ), (∀ t ∈ ts, 3 ≤ t ∧ t < 64) → mem 2 = H →
      Spec (copyCells ts) mem (3 * ts.length) (fun m' => (∀ t ∈ ts, m' t = mem (H + t)) ∧
        ∀ x, x ≠ 0 → x ∉ ts → m' x = mem x)
  | [], mem, _, _ => Spec.skip ⟨fun _ h => absurd h (by simp), fun _ _ _ => rfl⟩
  | t :: ts, mem, hts, h2 => by
    have ht := hts t (by simp)
    change Spec (copyCell t ;; copyCells ts) mem (3 * (ts.length + 1)) _
    refine Spec.mono (C := 3 + 3 * ts.length) (Q := fun mf => ∃ m₁ : ℕ → ℝ,
      (m₁ t = mem (H + t) ∧ ∀ x, x ≠ 0 → x ≠ t → m₁ x = mem x) ∧
      (∀ t' ∈ ts, mf t' = m₁ (H + t')) ∧ ∀ x, x ≠ 0 → x ∉ ts → mf x = m₁ x) ?_
      (by ring_nf; omega) ?_
    · refine Spec.seq (spec_copyCell ht.1 h2) fun m₁ h1 => ?_
      exact (spec_copyCells hH ts m₁ (fun t' h => hts t' (by simp [h]))
        (by rw [h1.2 2 (by omega) (by omega)]; exact h2)).mono le_rfl fun mf hf => ⟨m₁, h1, hf⟩
    rintro mf ⟨m₁, ⟨h1t, h1k⟩, hft, hfk⟩
    refine ⟨fun t' h => ?_, fun x hx hx2 => ?_⟩
    · rcases List.mem_cons.1 h with h | h
      · subst h
        by_cases hm : t' ∈ ts
        · rw [hft t' hm, h1k _ (by omega) (by have := (hts t' (by simp)).2; omega)]
        · rw [hfk t' (by omega) hm, h1t]
      · rw [hft t' h, h1k _ (by omega) (by have := (hts t' (by simp [h])).2; omega)]
    · simp only [List.mem_cons, not_or] at hx2
      rw [hfk x hx hx2.2, h1k x hx hx2.1]

private theorem spec_copyLow {H : ℕ} {mem : ℕ → ℝ} (hH : 64 ≤ H) (h2 : mem 2 = H) :
    Spec copyLow mem 192 (fun m' => (∀ x, x < 64 → m' x = mem (H + x)) ∧
      ∀ x, 64 ≤ x → m' x = mem x) := by
  have hts : ∀ t ∈ (List.range 61).reverse.map (· + 3), 3 ≤ t ∧ t < 64 := by
    intro t ht; simp only [List.mem_map, List.mem_reverse, List.mem_range] at ht
    obtain ⟨a, ha, rfl⟩ := ht; omega
  have hmem : ∀ t, 3 ≤ t → t < 64 → t ∈ (List.range 61).reverse.map (· + 3) := by
    intro t h3 h64; simp only [List.mem_map, List.mem_reverse, List.mem_range]
    exact ⟨t - 3, by omega, by omega⟩
  have hlen : 3 * ((List.range 61).reverse.map (· + 3)).length = 183 := by simp
  refine Spec.mono (Spec.seq (spec_copyCells hH _ mem hts h2) fun m₁ ⟨h1t, h1k⟩ => ?_)
    (by rw [hlen] : 3 * ((List.range 61).reverse.map (· + 3)).length +
      (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))) ≤ 192) (fun _ h => h)
  have h12 : m₁ 2 = H := by rw [h1k 2 (by omega) (fun h => by have := (hts 2 h).1; omega)]; exact h2
  refine Spec.seq (Spec.lit' 0 0 _) fun m₂ e₂ => ?_
  refine Spec.seq (Spec.add' 0 0 2 _) fun m₃ e₃ => ?_
  refine Spec.seq (Spec.lit' 1 1 _) fun m₄ e₄ => ?_
  refine Spec.seq (Spec.add' 1 1 2 _) fun m₅ e₅ => ?_
  refine Spec.seq (Spec.sub' 2 1 0 _) fun m₆ e₆ => ?_
  refine Spec.seq (Spec.add' 2 2 1 _) fun m₇ e₇ => ?_
  have k₇ : ∀ x, 3 ≤ x → m₇ x = m₁ x := by
    intro x hx
    rw [e₇, Function.update_of_ne (by omega), e₆, Function.update_of_ne (by omega), e₅,
      Function.update_of_ne (by omega), e₄, Function.update_of_ne (by omega), e₃,
      Function.update_of_ne (by omega), e₂, Function.update_of_ne (by omega)]
  have a0 : m₇ 0 = ((H + 0 : ℕ) : ℝ) := by
    rw [e₇, Function.update_of_ne (by omega), e₆, Function.update_of_ne (by omega), e₅,
      Function.update_of_ne (by omega), e₄, Function.update_of_ne (by omega), e₃,
      Function.update_self, e₂, Function.update_self, Function.update_of_ne (by omega), h12]
    push_cast; ring
  have a1 : m₇ 1 = ((H + 1 : ℕ) : ℝ) := by
    rw [e₇, Function.update_of_ne (by omega), e₆, Function.update_of_ne (by omega), e₅,
      Function.update_self, e₄, Function.update_self, Function.update_of_ne (by omega), e₃,
      Function.update_of_ne (by omega), e₂, Function.update_of_ne (by omega), h12]
    push_cast; ring
  have a2 : m₇ 2 = ((H + 2 : ℕ) : ℝ) := by
    have b1 : m₆ 1 = H + 1 := by
      rw [e₆, Function.update_of_ne (by omega), e₅, Function.update_self, e₄,
        Function.update_self, Function.update_of_ne (by omega), e₃, Function.update_of_ne
        (by omega), e₂, Function.update_of_ne (by omega), h12]; ring
    have b0 : m₅ 0 = H := by
      rw [e₅, Function.update_of_ne (by omega), e₄, Function.update_of_ne (by omega), e₃,
        Function.update_self, e₂, Function.update_self, Function.update_of_ne (by omega), h12]
      ring
    have b1' : m₅ 1 = H + 1 := by
      rw [e₅, Function.update_self, e₄, Function.update_self, Function.update_of_ne (by omega),
        e₃, Function.update_of_ne (by omega), e₂, Function.update_of_ne (by omega), h12]; ring
    rw [e₇, Function.update_self, b1, e₆, Function.update_self, b1', b0]
    push_cast; ring
  refine Spec.seq (Spec.read' a2) fun m₈ e₈ => ?_
  refine Spec.seq (Spec.read' (n := H + 1) (by
    rw [e₈, Function.update_of_ne (by omega)]; exact a1)) fun m₉ e₉ => ?_
  refine Spec.read' (n := H + 0) (by
    rw [e₉, Function.update_of_ne (by omega), e₈, Function.update_of_ne (by omega)]; exact a0)
    |>.mono le_rfl fun mf hf => ?_
  subst hf
  have hbuf : ∀ y, 64 ≤ y → m₁ y = mem y := fun y hy =>
    h1k y (by omega) (fun h => by have := (hts y h).2; omega)
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ 3 ≤ x) with h | h | h | h
    · subst h
      rw [Function.update_self, e₉, Function.update_of_ne (by omega), e₈,
        Function.update_of_ne (by omega), k₇ _ (by omega), hbuf _ (by omega)]
    · subst h
      rw [Function.update_of_ne (by omega), e₉, Function.update_self, e₈,
        Function.update_of_ne (by omega), k₇ _ (by omega), hbuf _ (by omega)]
    · subst h
      rw [Function.update_of_ne (by omega), e₉, Function.update_of_ne (by omega), e₈,
        Function.update_self, k₇ _ (by omega), hbuf _ (by omega)]
    · rw [Function.update_of_ne (by omega), e₉, Function.update_of_ne (by omega), e₈,
        Function.update_of_ne (by omega), k₇ _ h, h1t x (hmem x h hx)]
  · rw [Function.update_of_ne (by omega), e₉, Function.update_of_ne (by omega), e₈,
      Function.update_of_ne (by omega), k₇ _ (by omega), hbuf x hx]

theorem spec_phaseCopy {H L : ℕ} {mem : ℕ → ℝ} (hH : 64 ≤ H) (hLH : L ≤ H) (hL : 1 ≤ L)
    (h0 : mem 0 = 0) (h1 : mem 1 = 1) (h2 : mem 2 = H) (h19 : mem 19 = (L : ℝ) - 1) :
    Spec phaseCopy mem (L * 6 + 196) (fun m' => ∀ x, x < L → m' x = mem (H + x)) := by
  let N := L - 64
  refine Spec.mono ?_ (by omega : 1 + (1 + (N * (4 + 2) + 1 + 192)) ≤ L * 6 + 196)
    (fun _ h => h)
  refine Spec.seq (Spec.lit' 21 64 _) fun m₁ e₁ => ?_
  refine Spec.seq (Spec.add' 20 19 0 _) fun m₂ e₂ => ?_
  let I : ℕ → (ℕ → ℝ) → Prop := fun t mm =>
    mm 20 = (L : ℝ) - 1 - t ∧ mm 21 = 64 ∧ mm 2 = H ∧ mm 1 = 1 ∧
      (∀ x, L - t ≤ x → x < L → mm x = mem (H + x)) ∧
      (∀ x, x < L - t → x ≠ 20 → x ≠ 21 → x ≠ 23 → x ≠ 24 → mm x = mem x) ∧
      (∀ y, H ≤ y → mm y = mem y)
  refine Spec.seq (Spec.loop (a := 21) (b := 20) (body := iAdd 23 2 20 ;; iRead 24 23 ;;
    iWrite 20 24 ;; iSub 20 20 1) I N 4 ?_ ?_ ?_) fun m₃ ⟨h20, _, h32, _, hcp, hlow, hbuf⟩ => ?_
  · intro t ht mm ⟨i20, i21, i2, i1, icp, ilow, ibuf⟩
    have hT : 64 ≤ L - 1 - t := by omega
    have i20' : mm 20 = ((L - 1 - t : ℕ) : ℝ) := by
      rw [i20, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    refine ⟨by rw [i21, i20']; exact_mod_cast hT, ?_⟩
    refine Spec.mono ?_ (by norm_num : 1 + (1 + (1 + 1)) ≤ 4) (fun _ h => h)
    refine Spec.seq (Spec.add' 23 2 20 _) fun mm₁ e₁ => ?_
    have a₁ : mm₁ 23 = ((H + (L - 1 - t) : ℕ) : ℝ) := by
      rw [e₁, Function.update_self, i2, i20']; push_cast; ring
    refine Spec.seq (Spec.read' a₁) fun mm₂ e₂ => ?_
    refine Spec.seq (Spec.write' (n := L - 1 - t) (by
      rw [e₂, Function.update_of_ne (by omega), e₁, Function.update_of_ne (by omega)]
      exact i20')) fun mm₃ e₃ => ?_
    refine Spec.sub' 20 20 1 _ |>.mono le_rfl fun mf hf => ?_
    subst hf
    have k₃ : ∀ x, x ≠ 23 → x ≠ 24 → x ≠ L - 1 - t → mm₃ x = mm x := by
      intro x hx hx2 hx3
      rw [e₃, Function.update_of_ne hx3, e₂, Function.update_of_ne hx2, e₁,
        Function.update_of_ne hx]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_self, k₃ 20 (by omega) (by omega) (by omega),
        k₃ 1 (by omega) (by omega) (by omega), i20, i1]
      push_cast; ring
    · rw [Function.update_of_ne (by omega), k₃ 21 (by omega) (by omega) (by omega)]; exact i21
    · rw [Function.update_of_ne (by omega), k₃ 2 (by omega) (by omega) (by omega)]; exact i2
    · rw [Function.update_of_ne (by omega), k₃ 1 (by omega) (by omega) (by omega)]; exact i1
    · intro x hx1 hx2
      rw [Function.update_of_ne (by omega)]
      by_cases hx : x = L - 1 - t
      · subst hx
        rw [e₃, Function.update_self, e₂, Function.update_self, e₁,
          Function.update_of_ne (by omega), ibuf _ (by omega)]
      · rw [k₃ x (by omega) (by omega) hx]; exact icp x (by omega) hx2
    · intro x hx1 hx2 hx3 hx4 hx5
      rw [Function.update_of_ne hx2, k₃ x hx4 hx5 (by omega)]
      exact ilow x (by omega) hx2 hx3 hx4 hx5
    · intro y hy
      rw [Function.update_of_ne (by omega), k₃ y (by omega) (by omega) (by omega)]
      exact ibuf y hy
  · intro mm ⟨i20, i21, _⟩ hle
    rw [i21, i20] at hle
    rcases Nat.lt_or_ge L 64 with hL64 | hL64
    · have : N = 0 := by omega
      rw [this] at hle
      have : (L : ℝ) < 64 := by exact_mod_cast hL64
      push_cast at hle; linarith
    · have : (N : ℝ) = (L : ℝ) - 64 := by
        rw [show N = L - 64 from rfl, Nat.cast_sub hL64]; push_cast; ring
      rw [this] at hle; linarith
  · have k₂ : ∀ x, x ≠ 20 → x ≠ 21 → m₂ x = mem x := fun x hx hx2 => by
      rw [e₂, Function.update_of_ne hx, e₁, Function.update_of_ne hx2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e₂, Function.update_self, e₁, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), h19, h0]; push_cast; ring
    · rw [e₂, Function.update_of_ne (by omega), e₁, Function.update_self]; norm_num
    · rw [k₂ 2 (by omega) (by omega)]; exact h2
    · rw [k₂ 1 (by omega) (by omega)]; exact h1
    · intro x hx1 hx2; omega
    · intro x _ hx2 hx3 _ _; exact k₂ x hx2 hx3
    · intro y hy; exact k₂ y (by omega) (by omega)
  · refine (spec_copyLow hH h32).mono le_rfl fun mf ⟨hlo, hhi⟩ x hx => ?_
    rcases Nat.lt_or_ge x 64 with hx64 | hx64
    · rw [hlo x hx64, hbuf _ (by omega)]
    · rw [hhi x hx64, hcp x (by omega) hx]

private theorem spec_setL {mem : ℕ → ℝ} {n CNT Rb k : ℕ} (h1 : mem 1 = 1) (h4 : mem 4 = n)
    (h5 : mem 5 = k) (h12 : mem 12 = Rb) (h17 : mem 17 = CNT) :
    Spec setL mem 6 (fun m' => m' 2 = ((Rb + k + (CNT * n + CNT + 1) : ℕ) : ℝ) ∧
      m' 19 = ((CNT * n + CNT + 1 : ℕ) : ℝ) - 1 ∧
      ∀ x, x ≠ 2 → x ≠ 19 → x ≠ 30 → m' x = mem x) := by
  refine Spec.mono ?_ (by norm_num : 1 + (1 + (1 + (1 + (1 + 1)))) ≤ 6) (fun _ h => h)
  refine Spec.seq (Spec.mul' 30 17 4 _) fun m₁ e₁ => ?_
  refine Spec.seq (Spec.add' 30 30 17 _) fun m₂ e₂ => ?_
  refine Spec.seq (Spec.add' 30 30 1 _) fun m₃ e₃ => ?_
  refine Spec.seq (Spec.sub' 19 30 1 _) fun m₄ e₄ => ?_
  refine Spec.seq (Spec.add' 2 12 5 _) fun m₅ e₅ => ?_
  refine Spec.add' 2 2 30 _ |>.mono le_rfl fun mf hf => ?_
  subst hf e₅ e₄ e₃ e₂ e₁
  refine ⟨?_, ?_, ?_⟩
  · simp [h1, h4, h5, h12, h17]
  · simp [h1, h4, h17]
  · intro x hx hx2 hx3
    simp [hx, hx2, hx3]

private theorem pre_length_le {m n k : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (cols : Fin k → Fin n)
    (q : Fin k → ℕ) (t : ℕ) : ∀ s, s ≤ m → (pre M cols q t s).length ≤ t * m + s := by
  induction t with
  | zero =>
    intro s hs
    induction s with
    | zero => simp [pre, rowsOf]
    | succ s ih =>
      rw [pre_succ, List.length_append]
      have := ih (by omega)
      split_ifs <;> simp <;> omega
  | succ t ih =>
    intro s hs
    induction s with
    | zero => rw [pre_succ_zero]; have := ih m le_rfl; rw [Nat.succ_mul]; omega
    | succ s ih' =>
      rw [pre_succ, List.length_append]
      have := ih' (by omega)
      split_ifs <;> simp <;> omega

private theorem cost1_le {m n k CNT L : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hC : CNT ≤ k * m) (hL : L = CNT * n + CNT + 1) :
    1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((n * (k * (m * 18 + 15) + 5) + 2) +
      ((k * (m * (k * 20 + 22) + 5) + 3) + (6 + ((k * (k * 5 + m * 7 + 8 + (m * (k * 20 + n * 12
      + 29) + 2) + 3) + 4) + ((L * 6 + 196)))))))))))))))) ≤
      1000 * (k * m * n) + 1000 := by
  subst hL
  have hkm : k * m ≤ k * m * n := Nat.le_mul_of_pos_right _ hn
  have hk' : k ≤ k * m := Nat.le_mul_of_pos_right _ hm
  have hkk : k * k ≤ k * n := Nat.mul_le_mul_left _ hkn
  have hkkm : k * m * k ≤ k * m * n := Nat.mul_le_mul_left _ hkn
  have hnk : n ≤ k * n := Nat.le_mul_of_pos_left _ hk1
  have hkn' : k * n ≤ k * m * n := by
    rw [Nat.mul_right_comm]; exact Nat.le_mul_of_pos_right _ hm
  have hCn : CNT * n ≤ k * m * n := Nat.mul_le_mul_right _ hC
  have e1 : n * (k * (m * 18 + 15) + 5) = 18 * (k * m * n) + 15 * (k * n) + 5 * n := by ring
  have e2 : k * (m * (k * 20 + 22) + 5) = 20 * (k * m * k) + 22 * (k * m) + 5 * k := by ring
  have e3 : k * (k * 5 + m * 7 + 8 + (m * (k * 20 + n * 12 + 29) + 2) + 3) =
      5 * (k * k) + 7 * (k * m) + 20 * (k * m * k) + 12 * (k * m * n) + 29 * (k * m) +
        13 * k := by ring
  have e4 : (CNT * n + CNT + 1) * 6 = 6 * (CNT * n) + 6 * CNT + 6 := by ring
  rw [e1, e2, e3, e4]
  linarith

private theorem spec_general1 {m n k : ℕ} {M : Matrix (Fin m) (Fin n) Bool} {cols : Fin k → Fin n}
    {q : Fin k → ℕ} {inp mem : ℕ → ℝ} (hin : In1 m n k M cols q inp) (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hkn : k ≤ n) (h0 : mem 0 = 0) (h1 : mem 1 = 1) (h3 : mem 3 = m) (h4 : mem 4 = n)
    (hx : ∀ x, 64 ≤ x → mem x = inp x) (hq : ∀ u, q u ≤ k) (φ : Fin k → ℕ)
    (hφ : ∀ u (h : 1 ≤ q u ∧ q u - 1 < k), φ u < φ ⟨q u - 1, h.2⟩) (hφm : ∀ u, φ u ≤ m)
    (w : Fin n → Fin k) (hw : ∀ j i, (∀ r, M r j = M r (cols i)) ↔ i = w j) :
    Spec general1 mem (1000 * (k * m * n) + 1000) (fun m' =>
      m' 0 = (pre M cols q k 0).length ∧
      ∀ i (hi : i < (pre M cols q k 0).length),
        (∀ j : Fin n, m' (1 + i * n + j.val) = rowVal q w (pre M cols q k 0)[i] j) ∧
        m' (1 + (pre M cols q k 0).length * n + i) = ((pre M cols q k 0)[i]).1) := by
  set P := pre M cols q k 0 with hP
  set CNT := P.length with hCNT
  have hCNTle : CNT ≤ k * m := by have := pre_length_le M cols q k 0 (Nat.zero_le _); simpa
  set Wb := 66 + m * n + 1 + k + k with hWb
  set Rb := 66 + m * n + 1 + k + k + n with hRb
  set H := Rb + k + (CNT * n + CNT + 1) with hH
  set L := CNT * n + CNT + 1 with hL
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h => by have := (w ⟨0, hn⟩).isLt; omega
  refine Spec.mono (C := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((n * (k * (m * 18
      + 15) + 5) + 2) +
      ((k * (m * (k * 20 + 22) + 5) + 3) + (6 + ((k * (k * 5 + m * 7 + 8 + (m * (k * 20 + n * 12
      + 29) + 2) + 3) + 4) + ((L * 6 + 196))))))))))))))))) ?_ (cost1_le hm hn hk1 hkn hCNTle hL)
          (fun _ h => h)
  -- the set-up
  refine Spec.seq (Spec.mul' 23 3 4 _) fun m₁ e₁ => ?_
  refine Spec.seq (Spec.lit' 24 66 _) fun m₂ e₂ => ?_
  refine Spec.seq (Spec.add' 23 23 24 _) fun m₃ e₃ => ?_
  have a₃ : m₃ 23 = ((66 + m * n : ℕ) : ℝ) := by
    subst e₃ e₂ e₁; simp [h3, h4]; ring
  refine Spec.seq (Spec.read' a₃) fun m₄ e₄ => ?_
  have a₄ : m₄ 5 = k := by
    rw [e₄, Function.update_self, e₃, Function.update_of_ne (by omega), e₂,
      Function.update_of_ne (by omega), e₁, Function.update_of_ne (by omega), hx _ (by omega)]
    exact hin.hk
  have k₄ : ∀ x, x ≠ 5 → x ≠ 23 → x ≠ 24 → m₄ x = mem x := by
    intro x hx1 hx2 hx3
    rw [e₄, Function.update_of_ne hx1, e₃, Function.update_of_ne hx2, e₂,
      Function.update_of_ne hx3, e₁, Function.update_of_ne hx2]
  have a₄' : m₄ 23 = ((66 + m * n : ℕ) : ℝ) := by
    rw [e₄, Function.update_of_ne (by omega)]; exact a₃
  refine Spec.seq (Spec.add' 9 23 1 _) fun m₅ e₅ => ?_
  refine Spec.seq (Spec.add' 10 9 5 _) fun m₆ e₆ => ?_
  refine Spec.seq (Spec.add' 11 10 5 _) fun m₇ e₇ => ?_
  refine Spec.seq (Spec.add' 12 11 4 _) fun m₈ e₈ => ?_
  refine Spec.seq (Spec.sub' 6 3 1 _) fun m₉ e₉ => ?_
  refine Spec.seq (Spec.sub' 7 4 1 _) fun m₁₀ e₁₀ => ?_
  refine Spec.seq (Spec.sub' 8 5 1 _) fun m₁₁ e₁₁ => ?_
  have hb : Base1 m n k inp m₁₁ := by
    have g0 := k₄ 0 (by omega) (by omega) (by omega)
    have g1 := k₄ 1 (by omega) (by omega) (by omega)
    have g3 := k₄ 3 (by omega) (by omega) (by omega)
    have g4 := k₄ 4 (by omega) (by omega) (by omega)
    subst e₁₁ e₁₀ e₉ e₈ e₇ e₆ e₅
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (simp only [Function.update_apply]
                   norm_num [g0, g1, g3, g4, h0, h1, h3, h4, a₄, a₄']
                   done)
    intro x hx1 hx2
    simp only [Function.update_apply, show ¬ x = 6 by omega, show ¬ x = 7 by omega,
      show ¬ x = 8 by omega, show ¬ x = 9 by omega, show ¬ x = 10 by omega,
      show ¬ x = 11 by omega, show ¬ x = 12 by omega, ↓reduceIte]
    rw [k₄ x (by omega) (by omega) (by omega), hx x hx1]
  refine Spec.seq (spec_phaseW hin hb w hw) fun m₁₂ ⟨hb₁₂, hW₁₂, hk₁₂⟩ => ?_
  refine Spec.seq (spec_phaseCount hin hb₁₂) fun m₁₃ ⟨h17, hk₁₃⟩ => ?_
  have hb₁₃ : Base1 m n k inp m₁₃ := hb₁₂.of_eq fun x hx => hk₁₃ x (by omega)
  have hW₁₃ : ∀ j : Fin n, m₁₃ (Wb + j.val) = (w j).val := fun j => by
    rw [hk₁₃ _ (by omega)]; exact hW₁₂ j
  refine Spec.seq (spec_setL (Rb := Rb) hb₁₃.2.1 hb₁₃.2.2.2.1 hb₁₃.2.2.2.2.1
    hb₁₃.2.2.2.2.2.2.2.2.2.2.2.1 h17) fun m₁₄ ⟨h2, h19, hk₁₄⟩ => ?_
  have hb₁₄ : Base1 m n k inp m₁₄ := hb₁₃.of_eq fun x hx => hk₁₄ x (by omega) (by omega)
    (by omega)
  refine Spec.seq (spec_phaseEmit hin hb₁₄ hq φ hφ hφm w
    (fun j => by rw [hk₁₄ _ (by omega) (by omega) (by omega)]; exact hW₁₃ j)
    (H := H) (by omega) h2 (by rw [hk₁₄ 17 (by omega) (by omega) (by omega)]; exact h17))
    fun m₁₅ ⟨hH₁₅, hbuf, hk₁₅⟩ => ?_
  have g : ∀ x, x ≤ 12 ∨ x = 19 → m₁₅ x = m₁₄ x := fun x hx => hk₁₅ x (by omega)
  refine (spec_phaseCopy (H := H) (L := L) (by omega) (by omega) (by omega)
    (by rw [g 0 (by omega)]; exact hb₁₄.1) (by rw [g 1 (by omega)]; exact hb₁₄.2.1)
    (by rw [g 2 (by omega)]; exact h2) (by rw [g 19 (by omega), h19])).mono le_rfl ?_
  intro mf hmf
  refine ⟨?_, fun i hi => ⟨fun j => ?_, ?_⟩⟩
  · rw [hmf 0 (by omega), Nat.add_zero]; exact hH₁₅
  · have : i * n + j.val < CNT * n := by
      have := j.isLt
      calc i * n + j.val < i * n + n := by omega
        _ = (i + 1) * n := by ring
        _ ≤ CNT * n := Nat.mul_le_mul_right _ hi
    rw [hmf _ (by omega), show H + (1 + i * n + j.val) = H + 1 + i * n + j.val by ring]
    exact (hbuf i hi).1 j
  · have hiL : 1 + CNT * n + i < L := by rw [hL]; omega
    rw [hmf _ hiL, show H + (1 + CNT * n + i) = H + 1 + CNT * n + i by ring]
    exact (hbuf i hi).2

private theorem spec_prog1 {m n k : ℕ} {M : Matrix (Fin m) (Fin n) Bool} {cols : Fin k → Fin n}
    {q : Fin k → ℕ} {inp : ℕ → ℝ} (hin : In1 m n k M cols q inp) (hkn : k ≤ n)
    (hq : ∀ u, q u ≤ k) (φ : Fin k → ℕ)
    (hφ : ∀ u (h : 1 ≤ q u ∧ q u - 1 < k), φ u < φ ⟨q u - 1, h.2⟩) (hφm : ∀ u, φ u ≤ m)
    (w : Fin n → Fin k) (hw : ∀ j i, (∀ r, M r j = M r (cols i)) ↔ i = w j) :
    Spec prog1 inp (1000 * (k * m * n) + 1010) (fun out =>
      (1 ≤ m → 1 ≤ n →
        out 0 = (pre M cols q k 0).length ∧
        ∀ i (hi : i < (pre M cols q k 0).length),
          (∀ j : Fin n, out (1 + i * n + j.val) = rowVal q w (pre M cols q k 0)[i] j) ∧
          out (1 + (pre M cols q k 0).length * n + i) = ((pre M cols q k 0)[i]).1) ∧
      (¬ (1 ≤ m ∧ 1 ≤ n) → out 0 = 0)) := by
  refine Spec.mono ?_ (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (max (max (1000 * (k * m * n)
    + 1000) 0 + 2) 0 + 2)))))) ≤ 1000 * (k * m * n) + 1010) (fun _ h => h)
  refine Spec.seq (Spec.lit' 0 0 _) fun m₁ e₁ => ?_
  refine Spec.seq (Spec.lit' 1 1 _) fun m₂ e₂ => ?_
  refine Spec.seq (Spec.lit' 23 64 _) fun m₃ e₃ => ?_
  refine Spec.seq (Spec.read' (n := 64) (by rw [e₃, Function.update_self]))
    fun m₄ e₄ => ?_
  refine Spec.seq (Spec.lit' 23 65 _) fun m₅ e₅ => ?_
  refine Spec.seq (Spec.read' (n := 65) (by rw [e₅, Function.update_self]))
    fun m₆ e₆ => ?_
  have k₆ : ∀ x, 64 ≤ x → m₆ x = inp x := by
    intro x hx
    rw [e₆, Function.update_of_ne (by omega), e₅, Function.update_of_ne (by omega), e₄,
      Function.update_of_ne (by omega), e₃, Function.update_of_ne (by omega), e₂,
      Function.update_of_ne (by omega), e₁, Function.update_of_ne (by omega)]
  have h0 : m₆ 0 = 0 := by subst e₆ e₅ e₄ e₃ e₂ e₁; simp []
  have h1 : m₆ 1 = 1 := by subst e₆ e₅ e₄ e₃ e₂ e₁; simp []
  have h3 : m₆ 3 = m := by
    rw [e₆, Function.update_of_ne (by omega), e₅, Function.update_of_ne (by omega), e₄,
      Function.update_self, e₃, Function.update_of_ne (by omega), e₂,
      Function.update_of_ne (by omega), e₁, Function.update_of_ne (by omega)]
    exact hin.hm
  have h4 : m₆ 4 = n := by
    rw [e₆, Function.update_self, e₅, Function.update_of_ne (by omega), e₄,
      Function.update_of_ne (by omega), e₃, Function.update_of_ne (by omega), e₂,
      Function.update_of_ne (by omega), e₁, Function.update_of_ne (by omega)]
    exact hin.hn
  refine Spec.ite (fun hle => Spec.ite (fun hle' => ?_) (fun hlt => Spec.skip ?_))
    (fun hlt => Spec.skip ?_)
  · rw [h1, h3] at hle; rw [h1, h4] at hle'
    have hm : 1 ≤ m := by exact_mod_cast hle
    have hn : 1 ≤ n := by exact_mod_cast hle'
    refine (spec_general1 hin hm hn hkn h0 h1 h3 h4 k₆ hq φ hφ hφm w hw).mono le_rfl ?_
    intro mf hmf
    exact ⟨fun _ _ => hmf, fun h => absurd ⟨hm, hn⟩ h⟩
  · rw [h1, h4] at hlt
    refine ⟨fun _ hn => absurd (by exact_mod_cast hn) hlt, fun _ => h0⟩
  · rw [h1, h3] at hlt
    refine ⟨fun hm _ => absurd (by exact_mod_cast hm) hlt, fun _ => h0⟩

/-! ### Semantics of the first program -/

private theorem mem_rowsOf {m n k : ℕ} {M : Matrix (Fin m) (Fin n) Bool} {cols : Fin k → Fin n}
    {q : Fin k → ℕ} {v s : ℕ} {x : ℕ × ℕ} :
    x ∈ rowsOf M cols q v s ↔ x.1 < s ∧ uncovN M cols q x.1 v = true ∧ x.2 = v := by
  unfold rowsOf
  simp only [List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨r, ⟨hr, hu⟩, rfl⟩; exact ⟨hr, hu, rfl⟩
  · rintro ⟨hr, hu, h2⟩; exact ⟨x.1, ⟨hr, hu⟩, by rw [← h2]⟩

private theorem uncovN_lt {m n k : ℕ} {M : Matrix (Fin m) (Fin n) Bool} {cols : Fin k → Fin n}
    {q : Fin k → ℕ} {r v : ℕ} (h : uncovN M cols q r v = true) : r < m ∧ v < k := by
  unfold uncovN at h
  split_ifs at h with h'
  · exact h'

private theorem mem_pre {m n k : ℕ} {M : Matrix (Fin m) (Fin n) Bool} {cols : Fin k → Fin n}
    {q : Fin k → ℕ} {x : ℕ × ℕ} :
    x ∈ pre M cols q k 0 ↔ uncovN M cols q x.1 x.2 = true := by
  unfold pre
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, mem_rowsOf]
  constructor
  · rintro (⟨v, _, _, hu, h2⟩ | ⟨h, _⟩)
    · rw [h2]; exact hu
    · omega
  · intro hu
    have := uncovN_lt hu
    exact Or.inl ⟨x.2, this.2, this.1, hu, rfl⟩

private theorem nodup_pre {m n k : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (cols : Fin k → Fin n)
    (q : Fin k → ℕ) : (pre M cols q k 0).Nodup := by
  unfold pre
  rw [List.nodup_append]
  refine ⟨?_, by simp [rowsOf], by simp [rowsOf]⟩
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => ?_, ?_⟩
  · unfold rowsOf
    exact ((List.nodup_range).filter _).map (fun a b h => by simpa using h)
  · refine (List.nodup_range).pairwise_of_forall_ne fun a _ b _ hab => ?_
    rw [Function.onFun, List.disjoint_left]
    intro x hxa hxb
    rw [mem_rowsOf] at hxa hxb
    exact hab (hxa.2.2.symm.trans hxb.2.2)

private theorem reflTransGen_iff_of_surj {α β : Type*} {R : α → α → Prop} {R' : β → β → Prop}
    (f : α → β) (hf : Function.Injective f) (hs : ∀ y, ∃ x, f x = y)
    (hR : ∀ a b, R' (f a) (f b) ↔ R a b) {a b : α} :
    Relation.ReflTransGen R' (f a) (f b) ↔ Relation.ReflTransGen R a b := by
  constructor
  · intro h
    suffices H : ∀ y, Relation.ReflTransGen R' (f a) y → ∀ b, f b = y →
        Relation.ReflTransGen R a b from H _ h b rfl
    intro y hy
    induction hy with
    | refl => intro b hb; rw [hf hb]
    | @tail y z _ hyz ih =>
      intro b hb
      obtain ⟨c, rfl⟩ := hs y
      subst hb
      exact (ih c rfl).tail ((hR c b).1 hyz)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail ((hR _ _).2 hbc)

/-- **From a branching to its split.** One arithmetic program does the following for every
binary `m × n` matrix `M` with `k` distinct column supports and every branching `B` of its
containment digraph, given the input encoding of `EncodesOriginal` and `B` encoded from cell
`66 + m n` as in `EncodesBranching`. It halts within `1100 (1 + k m n)` executed instructions,
the final `halt` included, with a matrix `M'` with `m'` rows and a map `p` from its rows to the
rows of `M` encoded from cell `0` as in `EncodesSplit`, where `M'` is a conflict-free row split of
`M` along `p`, `m'` is the number `|U(B)|` of `B`-uncovered pairs and `M'` has `|I(B)|` distinct
rows, the number of `B`-irreducible vertices.

Source: Hujdurović, Husić, Milanič, Rizzi and Tomescu, "Perfect phylogenies via branchings in
acyclic digraphs and a generalization of Dilworth's theorem", ACM Transactions on Algorithms 14
(2018), https://doi.org/10.1145/3182178; arXiv:1701.05492, Theorem 2.1 and Definition 2.2. The
program, its machine model and the constant `1100` are derived here. -/
theorem exists_branchingSplit_program :
    ∃ code : List Instruction, ArithmeticProgram code ∧
      ∀ (m n k : ℕ) (M : Matrix (Fin m) (Fin n) Bool), M.colSupports.card = k →
        ∀ B : Digraph M.colSupports, M.containmentDigraph.IsBranching B →
        ∀ input : ℕ → ℝ, EncodesOriginal input M → EncodesBranching (66 + m * n) input M B →
        RunsWithin code input (1100 * (1 + (k * m * n : ℕ))) fun output =>
          ∃ (m' : ℕ) (M' : Matrix (Fin m') (Fin n) Bool) (p : Fin m' → Fin m),
            EncodesSplit 0 output m' M' p ∧ M'.IsRowSplit M p ∧ M'.IsConflictFree ∧
            m' = (M.uncoveredPairs B).card ∧
            M'.numDistinctRows = (M.irreducibleVertices B).card := by
  refine ⟨prog1.toCode, fun a b => Prog.exp_not_mem_toCode (by decide) a b, ?_⟩
  intro m n k M hk B hB input ⟨hi64, hi65, hiM⟩ ⟨k', cols, hk', hinj, himg, hik, hicols, hiq, hiadj⟩
  obtain rfl : k' = k := hk'.symm.trans hk
  choose q hqk hqv using hiq
  let vtx : Fin k' → M.colSupports := fun i =>
    ⟨M.colSupport (cols i), M.colSupport_mem_colSupports _⟩
  have vinj : Function.Injective vtx := fun a b h => hinj (congrArg Subtype.val h)
  have vsurj : ∀ x : M.colSupports, ∃ i, vtx i = x := by
    intro x
    have hx : (x : Finset (Fin m)) ∈ Finset.univ.image (fun i => M.colSupport (cols i)) := by
      rw [himg]; exact x.2
    rw [Finset.mem_image] at hx
    obtain ⟨i, _, hi⟩ := hx
    exact ⟨i, Subtype.ext hi⟩
  have vadj : ∀ i j, B.Adj (vtx i) (vtx j) ↔ q i = j.val + 1 := by
    intro i j
    rw [hiadj i j, hqv i]
    exact Nat.cast_inj
  have hw' : ∀ j : Fin n, ∃ i, vtx i = ⟨M.colSupport j, M.colSupport_mem_colSupports j⟩ :=
    fun j => vsurj _
  choose w hwv using hw'
  have hw : ∀ j i, (∀ r, M r j = M r (cols i)) ↔ i = w j := by
    intro j i
    constructor
    · intro h
      apply vinj
      rw [hwv j]
      apply Subtype.ext
      ext r
      simp only [vtx, Matrix.mem_colSupport, h r]
    · rintro rfl r
      have := congrArg Subtype.val (hwv j)
      simp only [vtx] at this
      rw [Bool.eq_iff_iff, ← Matrix.mem_colSupport, ← Matrix.mem_colSupport, this]
  have hkn : k' ≤ n := by
    rw [← hk', Matrix.colSupports]
    exact (Finset.card_image_le).trans (by simp)
  let φ : Fin k' → ℕ := fun u => (M.colSupport (cols u)).card
  have hφ : ∀ u (h : 1 ≤ q u ∧ q u - 1 < k'), φ u < φ ⟨q u - 1, h.2⟩ := by
    intro u h
    have hadj : B.Adj (vtx u) (vtx ⟨q u - 1, h.2⟩) := (vadj _ _).2 (by simp; omega)
    exact Finset.card_lt_card (hB.le hadj)
  have hφm : ∀ u, φ u ≤ m := fun u => (Finset.card_le_univ _).trans (by simp)
  have hin : In1 m n k' M cols q input :=
    ⟨hi64, hi65, fun i j => hiM i j, hik, hicols, hqv⟩
  obtain ⟨out, c, hex, hc, hpost⟩ := spec_prog1 hin hkn hqk φ hφ hφm w hw
  refine ⟨c + 1, out, Prog.Exec.run_toCode hex, ?_, ?_⟩
  · have : (c : ℝ) ≤ 1000 * ((k' * m * n : ℕ) : ℝ) + 1010 := by exact_mod_cast hc
    have hX : (0 : ℝ) ≤ ((k' * m * n : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at this hX ⊢
    linarith
  by_cases hmn : 1 ≤ m ∧ 1 ≤ n
  · obtain ⟨hout0, hrows⟩ := hpost.1 hmn.1 hmn.2
    set P := pre M cols q k' 0 with hP
    have hPu : ∀ i (hi : i < P.length), uncovN M cols q P[i].1 P[i].2 = true :=
      fun i hi => mem_pre.1 (List.getElem_mem hi)
    have huncov : ∀ (r : Fin m) (v : Fin k'),
        (r, vtx v) ∈ M.uncoveredPairs B ↔ uncovN M cols q r v = true := by
      intro r v
      rw [Matrix.mem_uncoveredPairs, uncovN_iff]
      simp only [vtx, Matrix.mem_colSupport, Covered, not_exists, not_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun u hu hr => ?_⟩
        exact h2 (vtx u) ((vadj u v).2 hu) (Matrix.mem_colSupport.2 hr)
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun u hu hr => ?_⟩
        obtain ⟨u', rfl⟩ := vsurj u
        exact h2 u' ((vadj u' v).1 hu) (Matrix.mem_colSupport.1 hr)
    let f : Fin P.length → M.uncoveredPairs B := fun i =>
      ⟨(⟨P[i].1, (uncovN_lt (hPu i i.isLt)).1⟩, vtx ⟨P[i].2, (uncovN_lt (hPu i i.isLt)).2⟩),
        (huncov _ _).2 (hPu i i.isLt)⟩
    have finj : Function.Injective f := by
      intro a b h
      have h1 := congrArg (fun x => x.1.1.val) h
      have h2 := vinj (congrArg (fun x => x.1.2) h)
      simp only [f] at h1 h2
      have h2' : P[a.val].2 = P[b.val].2 := congrArg Fin.val h2
      have : P[a.val] = P[b.val] := Prod.ext h1 h2'
      exact Fin.ext ((nodup_pre M cols q).getElem_inj_iff.1 this)
    have fsurj : Function.Surjective f := by
      rintro ⟨⟨r, X⟩, hx⟩
      obtain ⟨v, rfl⟩ := vsurj X
      have hmem : (r.val, v.val) ∈ P := mem_pre.2 ((huncov r v).1 hx)
      obtain ⟨i, hi, hiP⟩ := List.mem_iff_getElem.1 hmem
      refine ⟨⟨i, hi⟩, ?_⟩
      apply Subtype.ext
      simp only [f, Fin.getElem_fin]
      refine Prod.ext (Fin.ext ?_) (congrArg vtx (Fin.ext ?_))
      · simp [hiP]
      · simp [hiP]
    let e := Equiv.ofBijective f ⟨finj, fsurj⟩
    refine ⟨P.length, (M.branchingSplit B).submatrix e id, (fun x => x.1.1) ∘ e, ⟨?_, ?_, ?_⟩,
      (M.branchingSplit_isRowSplit hB.le).submatrix_equiv e,
      (M.branchingSplit_isConflictFree hB.rightUnique).submatrix e, ?_, ?_⟩
    · exact hout0
    · intro i j
      rw [show 0 + 1 + i.val * n + j.val = 1 + i.val * n + j.val by ring, (hrows i i.isLt).1 j]
      have hreach : ((M.branchingSplit B).submatrix e id i j = true) ↔
          ReachW q ⟨P[i.val].2, (uncovN_lt (hPu i i.isLt)).2⟩ (w j) := by
        simp only [Matrix.submatrix_apply, id, M.branchingSplit_apply]
        change Relation.ReflTransGen B.Adj (vtx _) _ ↔ _
        rw [← hwv j, reflTransGen_iff_of_surj vtx vinj vsurj vadj, walk_reach]
        rfl
      simp only [rowVal, (uncovN_lt (hPu i i.isLt)).2, ↓reduceDIte]
      by_cases hr : ReachW q ⟨P[i.val].2, (uncovN_lt (hPu i i.isLt)).2⟩ (w j)
      · rw [ite_eq_left hr, hreach.2 hr]; simp
      · rw [ite_eq_right hr, Bool.eq_false_iff.2 (fun h => hr (hreach.1 h))]; simp
    · intro i
      rw [show 0 + 1 + P.length * n + i.val = 1 + P.length * n + i.val by ring,
        (hrows i i.isLt).2]
      rfl
    · rw [← Fintype.card_fin P.length, Fintype.card_congr e, Fintype.card_coe]
    · rw [Matrix.numDistinctRows_submatrix_equiv, M.numDistinctRows_branchingSplit hB.le]
  · have hout0 := hpost.2 hmn
    have hempty : ∀ (r : Fin m) (j : Fin n), False := fun r j => hmn ⟨by
      have := r.isLt; omega, by have := j.isLt; omega⟩
    have hV : ∀ (x : M.colSupports) (r : Fin m), r ∈ (x : Finset (Fin m)) → False := by
      intro x r _
      obtain ⟨j, _⟩ := Matrix.mem_colSupports.1 x.2
      exact hempty r j
    refine ⟨0, fun i => i.elim0, fun i => i.elim0, ⟨?_, fun i => i.elim0, fun i => i.elim0⟩,
      ?_, ?_, ?_, ?_⟩
    · rw [hout0]; norm_num
    · intro i j
      exact ⟨fun _ => (hempty i j).elim, fun ⟨i', _⟩ => i'.elim0⟩
    · rintro j j' ⟨r, _⟩; exact r.elim0
    · symm
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      exact hV x.2 x.1 ((Matrix.mem_uncoveredPairs M).1 hx).1
    · have h0 : (M.irreducibleVertices B).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv
        obtain ⟨r, hr, _⟩ := (Matrix.mem_irreducibleVertices M).1 hv
        exact hV v r hr
      rw [h0]
      simp [Matrix.numDistinctRows]

end WantedExt.Biology.ConflictFreeRowSplitsWanted
