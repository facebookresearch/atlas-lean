/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BranchingSplitProgram

/-!
# Running times of the conflict-free row split and uncovering branching correspondence

`Matrix.conflictFreeRowSplit_branching_correspondence` proves Theorem 2.1 of Hujdurović, Husić,
Milanič, Rizzi and Tomescu (2018) without its running times. This module proves them, for the
unit-cost real RAM of `Cslib.Computability.RealExpRAM` without its `exp` instruction, with
matrices, row splits and branchings encoded in its memory as in
`Domains.Biology.CancerGenomics.ConflictFreeRowSplitEncodings`: the program of
`Domains.Biology.CancerGenomics.BranchingSplitProgram` turns a branching into its split in time
`O(kmn)`, and the program here turns a conflict-free row split with `m'` rows into a branching
in time `O(mn + m'k²)`, so the term `k^ω` of the bound is not needed.

The second program sorts the columns of `M` into classes of equal support by refining labels
row by row, takes the first column of each class as its representative, counts the support of
each representative in the split, and points each class whose split support `s` is nonempty at
the class whose split support is the least proper superset of `s`, if any. That is the branching
of `Matrix.isBranching_of_isRowSplit_of_cols`, the source's Lemma 2.3. Like the first program, it
writes its output to a buffer after its tables and copies the buffer to cell `0` last.

## Main results

* `exists_splitBranching_program`: the program from a split to a branching.
* `conflictFreeRowSplits_eq_minimumUncoveringBranchings`: both programs, with the correspondence.

## References

* M. Hujdurović, E. Husić, M. Milanič, R. Rizzi and A. I. Tomescu, "Perfect phylogenies via
  branchings in acyclic digraphs and a generalization of Dilworth's theorem", ACM Transactions on
  Algorithms 14 (2018), https://doi.org/10.1145/3182178; arXiv:1701.05492.
-/

@[expose] public section

namespace WantedExt.Biology.ConflictFreeRowSplitsWanted

open Cslib.Computability.RealExpRAM Prog

local infixr:30 " ;; " => Prog.seq

-- Evaluates reads of updated memories, deciding the address comparisons with `omega`.
local macro "upd" : tactic =>
  `(tactic| simp (disch := omega) only [Function.update_self, Function.update_of_ne])

/-! ### The program from a split to a branching -/

-- Word `dst` := `mem 9 + 1 + mem r * mem 4 + mem c`, the address of entry `(mem r, mem c)` of
-- the split matrix.
abbrev splitAddr (dst r c : ℕ) : Prog :=
  iMul dst r 4 ;; iAdd dst dst c ;; iAdd dst dst 9 ;; iAdd dst dst 1

-- Labels: `LAB[j]` := `0` for every column `j`, and one class.
def initLabels : Prog :=
  forLoop 15 7 1 (iAdd 23 11 15 ;; iWrite 23 0) ;; iAdd 13 1 0

-- Refines the labels by row `mem 14`.
def refineRow : Prog :=
  iSub 27 13 1 ;;
  forLoop 16 27 1 (iAdd 23 16 16 ;; iAdd 23 23 12 ;; iWrite 23 0 ;; iAdd 23 23 1 ;; iWrite 23 0) ;;
  iAdd 28 0 0 ;;
  forLoop 15 7 1 (
    iAdd 23 11 15 ;; iRead 24 23 ;;
    matAddr 25 14 15 26 ;; iRead 25 25 ;;
    iAdd 26 24 24 ;; iAdd 26 26 25 ;; iAdd 26 26 12 ;; iRead 29 26 ;;
    Prog.ite 29 0 (iAdd 28 28 1 ;; iWrite 26 28 ;; iAdd 29 28 0) Prog.skip ;;
    iSub 29 29 1 ;; iWrite 23 29) ;;
  iAdd 13 28 0

-- `REP[c]` := `1 +` the first column of class `c`.
def findReps : Prog :=
  iSub 27 13 1 ;;
  forLoop 16 27 1 (iAdd 23 17 16 ;; iWrite 23 0) ;;
  forLoop 15 7 1 (
    iAdd 23 11 15 ;; iRead 24 23 ;; iAdd 24 24 17 ;; iRead 25 24 ;;
    Prog.ite 25 0 (iAdd 26 15 1 ;; iWrite 24 26) Prog.skip)

-- Word `29` := entry `(mem 14, REP[mem 16] - 1)` of the split matrix.
def splitEntryU : Prog :=
  iAdd 24 17 16 ;; iRead 24 24 ;; iSub 24 24 1 ;; splitAddr 29 14 24 ;; iRead 29 29

-- Word `30` := entry `(mem 14, REP[mem 20] - 1)` of the split matrix.
def splitEntryV : Prog :=
  iAdd 24 17 20 ;; iRead 24 24 ;; iSub 24 24 1 ;; splitAddr 30 14 24 ;; iRead 30 30

-- `CARD[c]` := the number of rows of the split matrix in the support of `REP[c] - 1`.
def cards : Prog :=
  forLoop 16 27 1 (
    iAdd 31 0 0 ;;
    forLoop 14 8 1 (splitEntryU ;; iAdd 31 31 29) ;;
    iAdd 23 18 16 ;; iWrite 23 31)

-- `PTR[u]` := `1 +` the class `v` whose split support is the least proper superset of the
-- split support of class `u`, if that support is nonempty and has one, else `0`.
def parents : Prog :=
  forLoop 16 27 1 (
    iAdd 32 0 0 ;;
    iAdd 23 18 16 ;; iRead 33 23 ;;
    Prog.ite 1 33 (
      forLoop 20 27 1 (
        iAdd 23 18 20 ;; iRead 34 23 ;; iAdd 35 33 1 ;;
        Prog.ite 35 34 (
          iAdd 22 1 0 ;;
          forLoop 14 8 1 (splitEntryU ;; splitEntryV ;;
            Prog.ite 1 29 (Prog.ite 1 30 Prog.skip (iAdd 22 0 0)) Prog.skip) ;;
          Prog.ite 1 22 (
            Prog.ite 32 0 (iAdd 32 20 1 ;; iAdd 36 34 0)
              (Prog.ite 36 34 Prog.skip (iAdd 32 20 1 ;; iAdd 36 34 0))) Prog.skip) Prog.skip))
      Prog.skip ;;
    iAdd 23 37 16 ;; iWrite 23 32)

-- Writes `k`, the representatives and the parent pointers into the buffer.
def writeOut : Prog :=
  iAdd 30 13 13 ;; iAdd 30 30 1 ;; iSub 19 30 1 ;; iAdd 2 37 4 ;; iAdd 2 2 30 ;;
  iWrite 2 13 ;;
  forLoop 16 27 1 (
    iAdd 23 17 16 ;; iRead 24 23 ;; iSub 24 24 1 ;; iAdd 25 2 16 ;; iAdd 25 25 1 ;;
    iWrite 25 24 ;;
    iAdd 23 37 16 ;; iRead 24 23 ;; iAdd 25 25 13 ;; iWrite 25 24)

-- The program for nonempty matrices.
def general2 : Prog :=
  iMul 9 3 4 ;; iLit 23 66 ;; iAdd 9 9 23 ;; iRead 10 9 ;;
  iSub 6 3 1 ;; iSub 7 4 1 ;; iSub 8 10 1 ;;
  iMul 11 10 4 ;; iAdd 11 11 9 ;; iAdd 11 11 10 ;; iAdd 11 11 1 ;;
  iAdd 12 11 4 ;; iAdd 17 12 4 ;; iAdd 17 17 4 ;; iAdd 18 17 4 ;; iAdd 37 18 4 ;;
  initLabels ;;
  forLoop 14 6 1 refineRow ;;
  findReps ;; cards ;; parents ;; writeOut ;;
  phaseCopy

-- **From a conflict-free row split to a branching.**
def prog2 : Prog :=
  iLit 0 0 ;; iLit 1 1 ;; iLit 23 64 ;; iRead 3 23 ;; iLit 23 65 ;; iRead 4 23 ;;
  Prog.ite 1 4 (Prog.ite 1 3 general2 (iLit 2 0 ;; iLit 1 0 ;; iLit 0 1)) Prog.skip

/-- Input facts of the program from a split to a branching. -/
private structure In2 (m n m' : ℕ) (M : Matrix (Fin m) (Fin n) Bool)
    (M' : Matrix (Fin m') (Fin n) Bool) (p : Fin m' → Fin m) (inp : ℕ → ℝ) : Prop where
  hm : inp 64 = m
  hn : inp 65 = n
  hM : ∀ i j, inp (66 + i.val * n + j.val) = bv (M i j)
  hmp : inp (66 + m * n) = m'
  hM' : ∀ r j, inp (66 + m * n + 1 + r.val * n + j.val) = bv (M' r j)
  hp : ∀ r, inp (66 + m * n + 1 + m' * n + r.val) = (p r).val

/-- Registers and input cells kept throughout the general part of the second program. -/
private def Base2 (m n m' : ℕ) (inp mem : ℕ → ℝ) : Prop :=
  mem 0 = 0 ∧ mem 1 = 1 ∧ mem 3 = m ∧ mem 4 = n ∧ mem 6 = (m : ℝ) - 1 ∧
    mem 7 = (n : ℝ) - 1 ∧ mem 8 = (m' : ℝ) - 1 ∧ mem 9 = ((66 + m * n : ℕ) : ℝ) ∧
    mem 10 = m' ∧ mem 11 = ((66 + m * n + 1 + m' * n + m' : ℕ) : ℝ) ∧
    mem 12 = ((66 + m * n + 1 + m' * n + m' + n : ℕ) : ℝ) ∧
    mem 17 = ((66 + m * n + 1 + m' * n + m' + n + n + n : ℕ) : ℝ) ∧
    mem 18 = ((66 + m * n + 1 + m' * n + m' + n + n + n + n : ℕ) : ℝ) ∧
    mem 37 = ((66 + m * n + 1 + m' * n + m' + n + n + n + n + n : ℕ) : ℝ) ∧
    ∀ x, 64 ≤ x → x < 66 + m * n + 1 + m' * n + m' → mem x = inp x

/-- The registers that `Base2` reads. -/
private abbrev BaseReg2 (x : ℕ) : Prop :=
  x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 ∨ (6 ≤ x ∧ x ≤ 12) ∨ x = 17 ∨ x = 18 ∨ x = 37

private theorem Base2.of_eq {m n m' : ℕ} {inp mem mem' : ℕ → ℝ} (h : Base2 m n m' inp mem)
    (he : ∀ x, BaseReg2 x ∨ (64 ≤ x ∧ x < 66 + m * n + 1 + m' * n + m') → mem' x = mem x) :
    Base2 m n m' inp mem' := by
  obtain ⟨h0, h1, h3, h4, h6, h7, h8, h9, h10, h11, h12, h17, h18, h37, hx⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro x hx1 hx2; rw [he x (Or.inr ⟨hx1, hx2⟩)]; exact hx x hx1 hx2)
    | (rw [he _ (Or.inl (by unfold BaseReg2; omega))]; assumption)

private theorem In2.matEntry {m n m' : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {M' : Matrix (Fin m') (Fin n) Bool} {p : Fin m' → Fin m} {inp mem : ℕ → ℝ}
    (hin : In2 m n m' M M' p inp) (hb : Base2 m n m' inp mem) (r : Fin m) (c : Fin n) :
    mem (66 + r.val * n + c.val) = bv (M r c) := by
  have : r.val * n + c.val < m * n := by
    have := r.isLt; have := c.isLt
    calc r.val * n + c.val < r.val * n + n := by omega
      _ = (r.val + 1) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right _ (by omega)
  rw [hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by omega) (by omega), hin.hM]

private theorem In2.splitEntry {m n m' : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {M' : Matrix (Fin m') (Fin n) Bool} {p : Fin m' → Fin m} {inp mem : ℕ → ℝ}
    (hin : In2 m n m' M M' p inp) (hb : Base2 m n m' inp mem) (r : Fin m') (c : Fin n) :
    mem (66 + m * n + 1 + r.val * n + c.val) = bv (M' r c) := by
  have : r.val * n + c.val < m' * n := by
    have := r.isLt; have := c.isLt
    calc r.val * n + c.val < r.val * n + n := by omega
      _ = (r.val + 1) * n := by ring
      _ ≤ m' * n := Nat.mul_le_mul_right _ (by omega)
  rw [hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by omega) (by omega), hin.hM']

private theorem spec_splitAddr {dst r c : ℕ} {mem : ℕ → ℝ} {a b n σ : ℕ}
    (hcd : c ≠ dst) (hr : mem r = a) (hn : mem 4 = n) (hc : mem c = b) (h9 : mem 9 = σ)
    (h1 : mem 1 = 1) (h9d : dst ≠ 9) (h1d : dst ≠ 1) :
    Spec (splitAddr dst r c) mem 4 (fun m' => m' dst = ((σ + 1 + a * n + b : ℕ) : ℝ) ∧
      ∀ x, x ≠ dst → m' x = mem x) := by
  refine Spec.mono ?_ (by norm_num : 1 + (1 + (1 + 1)) ≤ 4) (fun _ h => h)
  refine Spec.seq (Spec.mul' dst r 4 _) fun m1 h1' => ?_
  refine Spec.seq (Spec.add' dst dst c _) fun m2 h2 => ?_
  refine Spec.seq (Spec.add' dst dst 9 _) fun m3 h3 => ?_
  refine Spec.add' dst dst 1 _ |>.mono le_rfl fun mf hf => ?_
  subst hf h3 h2 h1'
  refine ⟨?_, ?_⟩
  · simp only [Function.update_self, Function.update_of_ne hcd, Function.update_of_ne h9d.symm,
      Function.update_of_ne h1d.symm]
    rw [hr, hn, hc, h9, h1]
    push_cast
    ring
  · intro x hx
    simp [Function.update_of_ne hx]

private theorem spec_initLabels {m n m' : ℕ} {inp mem : ℕ → ℝ} (hb : Base2 m n m' inp mem) :
    Spec initLabels mem (n * 5 + 3) (fun mf =>
      (∀ j : Fin n, mf (66 + m * n + 1 + m' * n + m' + j.val) = 0) ∧ mf 13 = 1 ∧
      Keeps (fun x => x = 13 ∨ x = 15 ∨ x = 23 ∨
        (66 + m * n + 1 + m' * n + m' ≤ x ∧ x < 66 + m * n + 1 + m' * n + m' + n)) mem mf) := by
  have h0 := hb.1; have h1 := hb.2.1; have h7 := hb.2.2.2.2.2.1
  have h11 := hb.2.2.2.2.2.2.2.2.2.1
  set Lb := 66 + m * n + 1 + m' * n + m' with hLb
  let S : ℕ → Prop := fun x => x = 13 ∨ x = 15 ∨ x = 23 ∨ (Lb ≤ x ∧ x < Lb + n)
  let C : ℕ → (ℕ → ℝ) → Prop := fun t mm =>
    (∀ j : Fin n, j.val < t → mm (Lb + j.val) = 0) ∧ Keeps S mem mm
  refine Spec.mono ?_ (by omega : n * (2 + 3) + 2 + 1 ≤ n * 5 + 3) (fun _ h => h)
  refine Spec.seq (Spec.forLoop (i := 15) (lim := 7) (one := 1) n 2 C (by norm_num)
    (by norm_num) ?_ h7 h1 ?_) fun m₁ ⟨⟨hC0, hCk⟩, _, _, _⟩ => ?_
  · intro t ht mm ⟨hCz, hCk⟩ hmt hml hmo
    refine Spec.mono ?_ (by norm_num : 1 + 1 ≤ 2) (fun _ h => h)
    refine Spec.seq (Spec.add' 23 11 15 _) fun mm₁ e₁ => ?_
    have h23 : mm₁ 23 = ((Lb + t : ℕ) : ℝ) := by
      rw [e₁, Function.update_self, hCk 11 (by omega), h11, hmt]; push_cast; ring
    refine Spec.write' h23 |>.mono le_rfl fun mf hf => ?_
    subst hf
    have e : ∀ x, x ≠ 23 → x ≠ Lb + t → Function.update mm₁ (Lb + t) (mm₁ 0) x = mm x := by
      intro x hx hx2; rw [Function.update_of_ne hx2, e₁, Function.update_of_ne hx]
    refine ⟨(by rw [e 15 (by omega) (by omega)]; exact hmt),
      (by rw [e 7 (by omega) (by omega)]; exact hml),
      (by rw [e 1 (by omega) (by omega)]; exact hmo), ?_, ?_⟩
    · intro u hu
      rw [Function.update_of_ne (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
      · rw [e _ (by omega) (by omega)]; exact hCz u hu
      · rw [hu, Function.update_self, e₁, Function.update_of_ne (by omega), hCk 0 (by omega), h0]
    · intro x hx
      simp only [S, not_or, not_and, not_lt] at hx
      rw [Function.update_of_ne hx.2.1]
      by_cases hx2 : x = Lb + t
      · exfalso; have := hx.2.2.2 (by omega); omega
      · rw [e x hx.2.2.1 hx2]; exact hCk x (by simp only [S, not_or, not_and, not_lt]; exact hx)
  · exact ⟨fun u hu => absurd hu (Nat.not_lt_zero _), fun x hx => by
      rw [Function.update_of_ne (by simp only [S] at hx; omega)]⟩
  refine Spec.add' 13 1 0 _ |>.mono le_rfl fun mf hf => ?_
  subst hf
  refine ⟨fun j => ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact hC0 j j.isLt
  · rw [Function.update_self, hCk 1 (by omega), hCk 0 (by omega), h1, h0]; ring
  · intro x hx
    rw [Function.update_of_ne (by simp only [] at hx; omega)]
    exact hCk x hx

/-- Key of column `j` when refining labels `lab` by row `r`. -/
private def rkey {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (r : Fin m) (lab : Fin n → ℕ)
    (j : Fin n) : ℕ :=
  2 * lab j + (M r j).toNat

private theorem rkey_inj {m n : ℕ} {M : Matrix (Fin m) (Fin n) Bool} {r : Fin m} {lab : Fin n → ℕ}
    {j j' : Fin n} : rkey M r lab j = rkey M r lab j' ↔ lab j = lab j' ∧ M r j = M r j' := by
  unfold rkey
  constructor
  · intro h
    cases h1 : M r j <;> cases h2 : M r j' <;> simp [h1, h2] at h ⊢ <;> omega
  · rintro ⟨h1, h2⟩; rw [h1, h2]

private theorem spec_refineRow {m n m' : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {M' : Matrix (Fin m') (Fin n) Bool} {p : Fin m' → Fin m} {inp mem : ℕ → ℝ}
    (hin : In2 m n m' M M' p inp) (hb : Base2 m n m' inp mem) {r : Fin m} (hr : mem 14 = r)
    (lab : Fin n → ℕ) {cnt : ℕ} (hcnt : 1 ≤ cnt) (hcn : cnt ≤ n) (hlab : ∀ j, lab j < cnt)
    (hL : ∀ j : Fin n, mem (66 + m * n + 1 + m' * n + m' + j.val) = lab j)
    (h13 : mem 13 = cnt) :
    Spec refineRow mem (n * 30 + 7) (fun mf => ∃ (lab' : Fin n → ℕ) (cnt' : ℕ),
      mf 13 = cnt' ∧ (∀ j : Fin n, mf (66 + m * n + 1 + m' * n + m' + j.val) = lab' j) ∧
      (∀ j, lab' j < cnt') ∧ (∀ j j', lab' j = lab' j' ↔ (lab j = lab j' ∧ M r j = M r j')) ∧
      (∀ c < cnt', ∃ j, lab' j = c) ∧ 1 ≤ cnt' ∧ cnt' ≤ n ∧
      Keeps (fun x => (13 ≤ x ∧ x ≤ 29 ∧ x ≠ 14 ∧ x ≠ 17 ∧ x ≠ 18) ∨
        (66 + m * n + 1 + m' * n + m' ≤ x ∧ x < 66 + m * n + 1 + m' * n + m' + n + n + n))
        mem mf) := by
  have h0 := hb.1; have h1 := hb.2.1; have h4 := hb.2.2.2.1; have h7 := hb.2.2.2.2.2.1
  have h11 := hb.2.2.2.2.2.2.2.2.2.1; have h12 := hb.2.2.2.2.2.2.2.2.2.2.1
  set Lb := 66 + m * n + 1 + m' * n + m' with hLb
  set Tb := Lb + n with hTb
  let S : ℕ → Prop := fun x => (13 ≤ x ∧ x ≤ 29 ∧ x ≠ 14 ∧ x ≠ 17 ∧ x ≠ 18) ∨
    (Lb ≤ x ∧ x < Lb + n + n + n)
  have hn : 1 ≤ n := hcnt.trans hcn
  refine Spec.mono ?_ (by omega : 1 + (cnt * (5 + 3) + 2 + (1 + (n * (19 + 3) + 2 + 1))) ≤
    n * 30 + 7) (fun _ h => h)
  refine Spec.seq (Spec.sub' 27 13 1 _) fun m₁ e₁ => ?_
  have k₁ : ∀ x, x ≠ 27 → m₁ x = mem x := fun x hx => by rw [e₁, Function.update_of_ne hx]
  -- clearing the table
  let C : ℕ → (ℕ → ℝ) → Prop := fun t mm =>
    (∀ c, c < 2 * t → mm (Tb + c) = 0) ∧ Keeps S mem mm ∧
      ∀ x, x < Tb → x ≠ 16 → x ≠ 23 → mm x = m₁ x
  refine Spec.seq (Spec.forLoop (i := 16) (lim := 27) (one := 1) cnt 5 C (by norm_num)
    (by norm_num) ?_ (by rw [e₁, Function.update_self, h13, h1]) (by rw [k₁ 1 (by omega)]; exact h1)
    ?_) fun m₂ ⟨⟨hC0, hCk, hCl⟩, _, _, _⟩ => ?_
  · intro t ht mm ⟨hCz, hCk, hCl⟩ hmt hml hmo
    refine Spec.mono ?_ (by norm_num : 1 + (1 + (1 + (1 + 1))) ≤ 5) (fun _ h => h)
    refine Spec.seq (Spec.add' 23 16 16 _) fun mm₁ e₁ => ?_
    refine Spec.seq (Spec.add' 23 23 12 _) fun mm₂ e₂ => ?_
    have a₂ : mm₂ 23 = ((Tb + 2 * t : ℕ) : ℝ) := by
      rw [e₂, Function.update_self, e₁, Function.update_self, Function.update_of_ne (by omega),
        hCk 12 (by omega), h12, hmt]
      push_cast; ring
    refine Spec.seq (Spec.write' a₂) fun mm₃ e₃ => ?_
    refine Spec.seq (Spec.add' 23 23 1 _) fun mm₄ e₄ => ?_
    have a₄ : mm₄ 23 = ((Tb + (2 * t + 1) : ℕ) : ℝ) := by
      rw [e₄, Function.update_self, e₃, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), a₂, e₂, Function.update_of_ne (by omega), e₁,
        Function.update_of_ne (by omega), hmo]
      push_cast; ring
    refine Spec.write' a₄ |>.mono le_rfl fun mf hf => ?_
    subst hf
    have kf : ∀ x, x ≠ 23 → x ≠ Tb + 2 * t → x ≠ Tb + (2 * t + 1) →
        Function.update mm₄ (Tb + (2 * t + 1)) (mm₄ 0) x = mm x := by
      intro x hx hx2 hx3
      rw [Function.update_of_ne hx3, e₄, Function.update_of_ne hx, e₃, Function.update_of_ne hx2,
        e₂, Function.update_of_ne hx, e₁, Function.update_of_ne hx]
    have z0 : mm₄ 0 = 0 := by
      rw [e₄, Function.update_of_ne (by omega), e₃, Function.update_of_ne (by omega), e₂,
        Function.update_of_ne (by omega), e₁, Function.update_of_ne (by omega), hCk 0 (by omega),
        h0]
    refine ⟨(by rw [kf 16 (by omega) (by omega) (by omega)]; exact hmt),
      (by rw [kf 27 (by omega) (by omega) (by omega)]; exact hml),
      (by rw [kf 1 (by omega) (by omega) (by omega)]; exact hmo), ?_, ?_, ?_⟩
    · intro c hc
      rw [Function.update_of_ne (by omega)]
      by_cases hc1 : c = 2 * t + 1
      · rw [hc1, Function.update_self, z0]
      · by_cases hc2 : c = 2 * t
        · rw [Function.update_of_ne (by omega), e₄, Function.update_of_ne (by omega), e₃, hc2,
            Function.update_self, e₂, Function.update_of_ne (by omega), e₁,
            Function.update_of_ne (by omega), hCk 0 (by omega), h0]
        · rw [kf _ (by omega) (by omega) (by omega)]; exact hCz c (by omega)
    · intro x hx
      simp only [S, not_or, not_and, not_lt] at hx
      rw [Function.update_of_ne (by omega)]
      by_cases hx2 : x = Tb + 2 * t ∨ x = Tb + (2 * t + 1)
      · exfalso; have := hx.2 (by omega); omega
      · push Not at hx2
        rw [kf x (by omega) hx2.1 hx2.2]
        exact hCk x (by simp only [S, not_or, not_and, not_lt]; exact hx)
    · intro x hx hx2 hx3
      rw [Function.update_of_ne hx2, kf x hx3 (by omega) (by omega)]
      exact hCl x hx hx2 hx3
  · exact ⟨fun c hc => absurd hc (by omega), fun x hx => by
      rw [Function.update_of_ne (by simp only [S] at hx; omega), k₁ x (by
        simp only [S] at hx; omega)], fun x _ hx2 _ => Function.update_of_ne hx2 _ _⟩
  have hb₂ : Base2 m n m' inp m₂ := hb.of_eq fun x hx => hCk x (by simp only [S]; omega)
  refine Spec.seq (Spec.add' 28 0 0 _) fun m₃ e₃ => ?_
  have k₃ : ∀ x, x ≠ 28 → m₃ x = m₂ x := fun x hx => by rw [e₃, Function.update_of_ne hx]
  have g₃ : ∀ x, x < Lb → x ≠ 16 → x ≠ 23 → x ≠ 27 → x ≠ 28 → m₃ x = mem x := by
    intro x hx h16 h23 h27 h28
    rw [k₃ x h28, hCl x (by omega) h16 h23, k₁ x h27]
  let key := rkey M r lab
  have hkey : ∀ j, key j < 2 * cnt := fun j => by
    have := hlab j; simp only [key, rkey]; cases M r j <;> simp <;> omega
  let J : ℕ → (ℕ → ℝ) → Prop := fun t mm => ∃ (nl : ℕ → ℕ) (nc : ℕ),
    mm 28 = nc ∧
    (∀ c, c < 2 * cnt → mm (Tb + c) =
      if (∃ j : Fin n, j.val < t ∧ key j = c) then (nl c : ℝ) + 1 else 0) ∧
    (∀ j : Fin n, j.val < t → mm (Lb + j.val) = nl (key j)) ∧
    (∀ j : Fin n, t ≤ j.val → mm (Lb + j.val) = lab j) ∧
    (∀ j j' : Fin n, j.val < t → j'.val < t → nl (key j) = nl (key j') → key j = key j') ∧
    (∀ j : Fin n, j.val < t → nl (key j) < nc) ∧
    (∀ x < nc, ∃ j : Fin n, j.val < t ∧ nl (key j) = x) ∧ nc ≤ t ∧
    Keeps S mem mm ∧
    (∀ x, x < Lb → x ≠ 15 → (x < 23 ∨ 29 < x) → mm x = m₃ x)
  refine Spec.seq (Spec.forLoop (i := 15) (lim := 7) (one := 1) n 19 J (by norm_num)
    (by norm_num) ?_ (by rw [g₃ 7 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h7)
    (by rw [g₃ 1 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h1) ?_)
    fun m₄ ⟨⟨nl, nc, h28, hT, hLd, _, hinj, hlt, hsurj, hnc, hk4, hr4⟩, _, _, _⟩ => ?_
  · intro t ht mm ⟨nl, nc, j28, jT, jLd, jLu, jinj, jlt, jsurj, jnc, jk, jr⟩ hmt hml hmo
    let jt : Fin n := ⟨t, ht⟩
    have hbm : Base2 m n m' inp mm := hb.of_eq fun x hx => jk x (by simp only [S]; omega)
    have r14 : mm 14 = r := by
      rw [jr 14 (by omega) (by omega) (by omega), g₃ 14 (by omega) (by omega) (by omega)
        (by omega) (by omega)]; exact hr
    refine Spec.mono ?_ (by omega : 1 + (1 + (4 + (1 + (1 + (1 + (1 + (1 + ((max (1 + (1 + 1)) 0
        + 2) + (1 +
      (1)))))))))) ≤ 19) (fun _ h => h)
    refine Spec.seq (Spec.add' 23 11 15 _) fun mm₁ e₁ => ?_
    have a₁ : mm₁ 23 = ((Lb + t : ℕ) : ℝ) := by
      rw [e₁, Function.update_self, hbm.2.2.2.2.2.2.2.2.2.1, hmt]; simp only [hLb]; push_cast; ring
    refine Spec.seq (Spec.read' a₁) fun mm₂ e₂ => ?_
    have a₂ : mm₂ 24 = lab jt := by
      rw [e₂, Function.update_self, e₁, Function.update_of_ne (by omega)]
      exact jLu jt le_rfl
    have k₂ : ∀ x, x ≠ 23 → x ≠ 24 → mm₂ x = mm x := fun x hx hx2 => by
      rw [e₂, Function.update_of_ne hx2, e₁, Function.update_of_ne hx]
    refine Spec.seq (spec_matAddr (a := r) (b := t) (n := n) (by norm_num) (by norm_num)
      (by rw [k₂ 14 (by omega) (by omega)]; exact r14)
      (by rw [k₂ 4 (by omega) (by omega)]; exact hbm.2.2.2.1)
      (by rw [k₂ 15 (by omega) (by omega)]; exact hmt)) fun mm₃ ⟨a₃, k₃'⟩ => ?_
    refine Spec.seq (Spec.read' a₃) fun mm₄ e₄ => ?_
    have a₄ : mm₄ 25 = bv (M r jt) := by
      rw [e₄, Function.update_self, k₃' _ (by omega), k₂ _ (by omega) (by omega)]
      exact hin.matEntry hbm r jt
    have k₄ : ∀ x, x ≠ 23 → x ≠ 24 → x ≠ 25 → x ≠ 26 → mm₄ x = mm x := fun x hx hx2 hx3 hx4 => by
      rw [e₄, Function.update_of_ne hx3, k₃' x (by omega), k₂ x hx hx2]
    refine Spec.seq (Spec.add' 26 24 24 _) fun mm₅ e₅ => ?_
    refine Spec.seq (Spec.add' 26 26 25 _) fun mm₆ e₆ => ?_
    refine Spec.seq (Spec.add' 26 26 12 _) fun mm₇ e₇ => ?_
    have a₇ : mm₇ 26 = ((Tb + key jt : ℕ) : ℝ) := by
      have b24 : mm₄ 24 = lab jt := by
        rw [e₄, Function.update_of_ne (by omega), k₃' 24 (by omega)]; exact a₂
      rw [e₇, Function.update_self, e₆, Function.update_self, e₅, Function.update_self,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), b24, a₄, k₄ 12 (by omega) (by omega) (by omega)
        (by omega), hbm.2.2.2.2.2.2.2.2.2.2.1]
      simp only [key, rkey, bv, hTb, hLb]
      push_cast; ring
    refine Spec.seq (Spec.read' a₇) fun mm₈ e₈ => ?_
    have k₇ : ∀ x, x ≠ 26 → mm₇ x = mm₄ x := fun x hx => by
      rw [e₇, Function.update_of_ne hx, e₆, Function.update_of_ne hx, e₅, Function.update_of_ne hx]
    have k₈ : ∀ x, x ≠ 23 → x ≠ 24 → x ≠ 25 → x ≠ 26 → x ≠ 29 → mm₈ x = mm x :=
      fun x hx hx2 hx3 hx4 hx5 => by
        rw [e₈, Function.update_of_ne hx5, k₇ x hx4, k₄ x hx hx2 hx3 hx4]
    have a₈ : mm₈ 29 = if (∃ j : Fin n, j.val < t ∧ key j = key jt) then (nl (key jt) : ℝ) + 1
        else 0 := by
      rw [e₈, Function.update_self, k₇ _ (by omega), k₄ _ (by omega) (by omega) (by omega)
        (by omega)]
      exact jT _ (hkey jt)
    have b23 : mm₈ 23 = ((Lb + t : ℕ) : ℝ) := by
      rw [e₈, Function.update_of_ne (by omega), k₇ 23 (by omega), e₄,
        Function.update_of_ne (by omega), k₃' 23 (by omega), e₂, Function.update_of_ne (by omega)]
      exact a₁
    have b26 : mm₈ 26 = ((Tb + key jt : ℕ) : ℝ) := by
      rw [e₈, Function.update_of_ne (by omega)]; exact a₇
    have b28 : mm₈ 28 = nc := by
      rw [k₈ 28 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact j28
    have hTt : Tb + key jt < Tb + 2 * n := by have := hkey jt; omega
    by_cases hseen : ∃ j : Fin n, j.val < t ∧ key j = key jt
    · -- the key was met before: keep its label
      rw [ite_eq_left hseen] at a₈
      refine Spec.seq (Spec.ite (Q := (· = mm₈)) (fun hle => absurd hle (by
        rw [a₈, k₈ 0 (by omega) (by omega) (by omega) (by omega) (by omega), hbm.1]
        exact not_le.2 (by positivity))) (fun _ => Spec.skip rfl)) fun mm₉ e₉ => ?_
      subst e₉
      refine Spec.seq (Spec.sub' 29 29 1 _) fun mm₁₀ e₁₀ => ?_
      refine Spec.write' (n := Lb + t) (by rw [e₁₀, Function.update_of_ne (by omega)]; exact b23)
        |>.mono le_rfl fun mf hf => ?_
      subst hf
      have hv : mm₁₀ 29 = nl (key jt) := by
        rw [e₁₀, Function.update_self, a₈, k₈ 1 (by omega) (by omega) (by omega) (by omega)
          (by omega), hmo]; ring
      have kf : ∀ x, x ≠ 23 → x ≠ 24 → x ≠ 25 → x ≠ 26 → x ≠ 29 → x ≠ Lb + t →
          Function.update mm₁₀ (Lb + t) (mm₁₀ 29) x = mm x := fun x h1' h2' h3' h4' h5' h6' => by
        rw [Function.update_of_ne h6', e₁₀, Function.update_of_ne h5', k₈ x h1' h2' h3' h4' h5']
      obtain ⟨j0, hj0, hj0k⟩ := hseen
      have f15 := kf 15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have f7 := kf 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have f1 := kf 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨f15.trans hmt, f7.trans hml, f1.trans hmo, nl, nc, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        by omega, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), kf 28 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)]; exact j28
      · intro c hc
        rw [Function.update_of_ne (by omega), kf _ (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega), jT c hc]
        congr 1
        apply propext
        constructor
        · rintro ⟨j, hj, hjc⟩; exact ⟨j, by omega, hjc⟩
        · rintro ⟨j, hj, hjc⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
          · exact ⟨j, hj, hjc⟩
          · have : j = jt := Fin.ext hj
            subst this; exact ⟨j0, hj0, hj0k.trans hjc⟩
      · intro j hj
        rw [Function.update_of_ne (by omega)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · have hne : Lb + j.val ≠ Lb + t := by omega
          rw [kf _ (by omega) (by omega) (by omega) (by omega) (by omega) hne]
          exact jLd j hj
        · have : j = jt := Fin.ext hj
          subst this
          rw [Function.update_self, hv]
      · intro j hj
        rw [Function.update_of_ne (by omega),
          kf _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact jLu j (by omega)
      · intro j j' hj hj' h
        have red : ∀ i : Fin n, i.val < t + 1 → ∃ i', i'.val < t ∧ key i' = key i := by
          intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
          · exact ⟨i, hi, rfl⟩
          · have : i = jt := Fin.ext hi
            subst this; exact ⟨j0, hj0, hj0k⟩
        obtain ⟨i, hi, hik⟩ := red j hj
        obtain ⟨i', hi', hik'⟩ := red j' hj'
        rw [← hik, ← hik'] at h ⊢
        exact jinj i i' hi hi' h
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · exact jlt j hj
        · have : j = jt := Fin.ext hj
          subst this; rw [← hj0k]; exact jlt j0 hj0
      · intro x hx
        obtain ⟨j, hj, hjx⟩ := jsurj x hx
        exact ⟨j, by omega, hjx⟩
      · intro x hx
        simp only [S, not_or, not_and, not_lt] at hx
        rw [Function.update_of_ne (by omega), kf x (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)]
        exact jk x (by simp only [S, not_or, not_and, not_lt]; exact hx)
      · intro x hx hx2 hx3
        rw [Function.update_of_ne hx2, kf x (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)]
        exact jr x hx hx2 hx3
    · -- a new key: the next label
      rw [ite_eq_right hseen] at a₈
      have hTL : Lb + t < Tb := by omega
      refine Spec.seq (Q := fun mf => mf 29 = (nc : ℝ) + 1 ∧ mf 28 = (nc : ℝ) + 1 ∧
          mf (Tb + key jt) = (nc : ℝ) + 1 ∧
          ∀ x, x ≠ 28 → x ≠ 29 → x ≠ Tb + key jt → mf x = mm₈ x)
        (Spec.ite (fun _ => ?_) (fun hlt' => absurd (by
          rw [a₈, k₈ 0 (by omega) (by omega) (by omega) (by omega) (by omega), hbm.1]) hlt'))
        fun mm₉ ⟨g29, g28, gT, gk⟩ => ?_
      · refine Spec.mono ?_ (by norm_num : 1 + (1 + 1) ≤ 3) (fun _ h => h)
        refine Spec.seq (Spec.add' 28 28 1 _) fun n₁ f₁ => ?_
        have v28 : n₁ 28 = (nc : ℝ) + 1 := by
          rw [f₁, Function.update_self, b28, k₈ 1 (by omega) (by omega) (by omega) (by omega)
            (by omega), hmo]
        refine Spec.seq (Spec.write' (n := Tb + key jt) (by
          rw [f₁, Function.update_of_ne (by omega)]; exact b26)) fun n₂ f₂ => ?_
        have w28 : n₂ 28 = (nc : ℝ) + 1 := by rw [f₂, Function.update_of_ne (by omega), v28]
        have w0 : n₂ 0 = 0 := by
          rw [f₂, Function.update_of_ne (by omega), f₁, Function.update_of_ne (by omega),
            k₈ 0 (by omega) (by omega) (by omega) (by omega) (by omega), hbm.1]
        refine Spec.add' 29 28 0 _ |>.mono le_rfl fun nf hf => ?_
        subst hf
        refine ⟨by rw [Function.update_self, w28, w0]; ring,
          by rw [Function.update_of_ne (by omega), w28],
          by rw [Function.update_of_ne (by omega), f₂, Function.update_self, v28],
          fun x h1' h2' h3' => by
            rw [Function.update_of_ne h2', f₂, Function.update_of_ne h3', f₁,
              Function.update_of_ne h1']⟩
      refine Spec.seq (Spec.sub' 29 29 1 _) fun mm₁₀ e₁₀ => ?_
      refine Spec.write' (n := Lb + t) (by
          rw [e₁₀, Function.update_of_ne (by omega), gk 23 (by omega) (by omega) (by omega)]
          exact b23)
        |>.mono le_rfl fun mf hf => ?_
      subst hf
      have hv : mm₁₀ 29 = nc := by rw [e₁₀, Function.update_self, g29, gk 1 (by omega) (by omega)
        (by omega), k₈ 1 (by omega) (by omega) (by omega) (by omega) (by omega), hmo]; ring
      have kf : ∀ x, x ≠ 23 → x ≠ 24 → x ≠ 25 → x ≠ 26 → x ≠ 28 → x ≠ 29 → x ≠ Lb + t →
          x ≠ Tb + key jt → Function.update mm₁₀ (Lb + t) (mm₁₀ 29) x = mm x :=
        fun x h1' h2' h3' h4' h5' h6' h7' h8' => by
          rw [Function.update_of_ne h7', e₁₀, Function.update_of_ne h6', gk x h5' h6' h8',
            k₈ x h1' h2' h3' h4' h6']
      have f15 := kf 15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      have f7 := kf 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      have f1 := kf 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      have hne : ∀ j : Fin n, j.val < t → key j ≠ key jt := fun j hj h => hseen ⟨j, hj, h⟩
      let nl' := Function.update nl (key jt) nc
      have nl'o : ∀ j : Fin n, j.val < t → nl' (key j) = nl (key j) := fun j hj =>
        Function.update_of_ne (hne j hj) _ _
      have nl't : nl' (key jt) = nc := Function.update_self _ _ _
      refine ⟨f15.trans hmt, f7.trans hml, f1.trans hmo, nl', nc + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        by omega, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), e₁₀,
          Function.update_of_ne (by omega), g28]; push_cast; ring
      · intro c hc
        rw [Function.update_of_ne (by omega)]
        by_cases hck : c = key jt
        · subst hck
          rw [Function.update_of_ne (by omega), e₁₀, Function.update_of_ne (by omega), gT,
            ite_eq_left ⟨jt, by simp [jt], rfl⟩, nl't]
        · rw [kf _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega), jT c hc, show nl' c = nl c from Function.update_of_ne hck _ _]
          congr 1
          apply propext
          constructor
          · rintro ⟨j, hj, hjc⟩; exact ⟨j, by omega, hjc⟩
          · rintro ⟨j, hj, hjc⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
            · exact ⟨j, hj, hjc⟩
            · have : j = jt := Fin.ext hj
              subst this; exact absurd hjc.symm hck
      · intro j hj
        rw [Function.update_of_ne (by omega)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · rw [kf _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by have := hkey j; omega), nl'o j hj]
          exact jLd j hj
        · have : j = jt := Fin.ext hj
          subst this
          rw [Function.update_self, hv, nl't]
      · intro j hj
        rw [Function.update_of_ne (by omega),
          kf _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by have := hkey j; omega)]
        exact jLu j (by omega)
      · intro j j' hj hj' h
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj <;>
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | hj'
        · rw [nl'o j hj, nl'o j' hj'] at h; exact jinj j j' hj hj' h
        · have : j' = jt := Fin.ext hj'
          subst this
          rw [nl'o j hj, nl't] at h; exact absurd h (Nat.ne_of_lt (jlt j hj))
        · have : j = jt := Fin.ext hj
          subst this
          rw [nl'o j' hj', nl't] at h; exact absurd h.symm (Nat.ne_of_lt (jlt j' hj'))
        · rw [show j = j' from Fin.ext (hj.trans hj'.symm)]
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · rw [nl'o j hj]; exact (jlt j hj).trans (Nat.lt_succ_self _)
        · have : j = jt := Fin.ext hj
          subst this; rw [nl't]; exact Nat.lt_succ_self _
      · intro x hx
        rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | hx
        · obtain ⟨j, hj, hjx⟩ := jsurj x hx
          exact ⟨j, by omega, by rw [nl'o j hj, hjx]⟩
        · exact ⟨jt, by simp [jt], by rw [nl't, hx]⟩
      · intro x hx
        simp only [S, not_or, not_and, not_lt] at hx
        rw [Function.update_of_ne (by omega), kf x (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by have := hkey jt; omega)]
        exact jk x (by simp only [S, not_or, not_and, not_lt]; exact hx)
      · intro x hx hx2 hx3
        rw [Function.update_of_ne hx2, kf x (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]
        exact jr x hx hx2 hx3
  · refine ⟨fun _ => 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), e₃, Function.update_self, hb₂.1]; norm_num
    · intro c hc
      rw [Function.update_of_ne (by omega), k₃ _ (by omega), hC0 c hc]
      simp
    · intro j hj; exact absurd hj (Nat.not_lt_zero _)
    · intro j _
      rw [Function.update_of_ne (by omega), k₃ _ (by omega), hCl _ (by omega) (by omega)
        (by omega), k₁ _ (by omega)]
      exact hL j
    · intro j _ hj; exact absurd hj (Nat.not_lt_zero _)
    · intro j hj; exact absurd hj (Nat.not_lt_zero _)
    · intro x hx; exact absurd hx (Nat.not_lt_zero _)
    · intro x hx
      have hx' : x ≠ 15 ∧ x ≠ 28 := by simp only [S] at hx; omega
      rw [Function.update_of_ne hx'.1, k₃ x hx'.2]
      exact hCk x hx
    · intro x _ hx2 _; exact Function.update_of_ne hx2 _ _
  refine Spec.add' 13 28 0 _ |>.mono le_rfl fun mf hf => ?_
  subst hf
  have z0 : m₄ 0 = 0 := by
    rw [hr4 0 (by omega) (by omega) (by omega), g₃ 0 (by omega) (by omega) (by omega) (by omega)
      (by omega), h0]
  refine ⟨fun j => nl (key j), nc, ?_, fun j => ?_, fun j => hlt j j.isLt, fun j j' => ?_,
    fun c hc => ?_, ?_, by omega, fun x hx => ?_⟩
  · rw [Function.update_self, h28, z0]; ring
  · rw [Function.update_of_ne (by omega)]; exact hLd j j.isLt
  · constructor
    · intro h; exact rkey_inj.1 (hinj j j' j.isLt j'.isLt h)
    · intro h; change nl (key j) = nl (key j'); rw [show key j = key j' from rkey_inj.2 h]
  · obtain ⟨j, _, hj⟩ := hsurj c hc; exact ⟨j, hj⟩
  · have := hlt ⟨0, hn⟩ hn; omega
  · rw [Function.update_of_ne (by simp only [] at hx; omega)]; exact hk4 x hx


private theorem spec_rows {m n m' : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {M' : Matrix (Fin m') (Fin n) Bool} {p : Fin m' → Fin m} {inp mem : ℕ → ℝ}
    (hin : In2 m n m' M M' p inp) (hb : Base2 m n m' inp mem) (hn : 1 ≤ n)
    (hL : ∀ j : Fin n, mem (66 + m * n + 1 + m' * n + m' + j.val) = 0) (h13 : mem 13 = 1) :
    Spec (forLoop 14 6 1 refineRow) mem (m * (n * 30 + 10) + 2) (fun mf =>
      ∃ (lab : Fin n → ℕ) (k : ℕ), mf 13 = k ∧
        (∀ j : Fin n, mf (66 + m * n + 1 + m' * n + m' + j.val) = lab j) ∧
        (∀ j, lab j < k) ∧ (∀ j j', lab j = lab j' ↔ ∀ r, M r j = M r j') ∧
        (∀ c < k, ∃ j, lab j = c) ∧ 1 ≤ k ∧ k ≤ n ∧
        Keeps (fun x => (13 ≤ x ∧ x ≤ 29 ∧ x ≠ 17 ∧ x ≠ 18) ∨
          (66 + m * n + 1 + m' * n + m' ≤ x ∧ x < 66 + m * n + 1 + m' * n + m' + n + n + n))
          mem mf) := by
  have h1 := hb.2.1; have h6 := hb.2.2.2.2.1
  set Lb := 66 + m * n + 1 + m' * n + m' with hLb
  let S : ℕ → Prop := fun x => (13 ≤ x ∧ x ≤ 29 ∧ x ≠ 17 ∧ x ≠ 18) ∨ (Lb ≤ x ∧ x < Lb + n + n + n)
  let R : ℕ → (ℕ → ℝ) → Prop := fun t mm => ∃ (lab : Fin n → ℕ) (cnt : ℕ), mm 13 = cnt ∧
    (∀ j : Fin n, mm (Lb + j.val) = lab j) ∧ (∀ j, lab j < cnt) ∧
    (∀ j j', lab j = lab j' ↔ ∀ r : Fin m, r.val < t → M r j = M r j') ∧
    (∀ c < cnt, ∃ j, lab j = c) ∧ 1 ≤ cnt ∧ cnt ≤ n ∧ Keeps S mem mm
  refine (Spec.forLoop (i := 14) (lim := 6) (one := 1) m (n * 30 + 7) R (by norm_num)
    (by norm_num) ?_ h6 h1 ?_).mono le_rfl ?_
  · intro t ht mm ⟨lab, cnt, r13, rL, rlt, riff, rsurj, r1, rn, rk⟩ hmt hml hmo
    have hbm : Base2 m n m' inp mm := hb.of_eq fun x hx => rk x (by simp only [S]; omega)
    refine (spec_refineRow hin hbm (r := ⟨t, ht⟩) hmt lab r1 rn rlt rL r13).mono le_rfl ?_
    rintro mf ⟨lab', cnt', f13, fL, flt, fiff, fsurj, f1, fn, fk⟩
    have g : ∀ x, ¬ ((13 ≤ x ∧ x ≤ 29 ∧ x ≠ 14 ∧ x ≠ 17 ∧ x ≠ 18) ∨
        (Lb ≤ x ∧ x < Lb + n + n + n)) → mf x = mm x := fk
    refine ⟨by rw [g 14 (by omega)]; exact hmt, by rw [g 6 (by omega)]; exact hml,
      by rw [g 1 (by omega)]; exact hmo, lab', cnt', ?_, fun j => ?_, flt, fun j j' => ?_,
      fsurj, f1, fn, fun x hx => ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact f13
    · rw [Function.update_of_ne (by omega)]; exact fL j
    · rw [fiff, riff]
      constructor
      · rintro ⟨h1', h2'⟩ r hr
        rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | hr
        · exact h1' r hr
        · have : r = ⟨t, ht⟩ := Fin.ext hr
          subst this; exact h2'
      · intro h
        exact ⟨fun r hr => h r (by omega), h ⟨t, ht⟩ (by simp)⟩
    · have hx' : x ≠ 14 := by simp only [S] at hx; omega
      rw [Function.update_of_ne hx', g x (by simp only [S] at hx; omega)]
      exact rk x hx
  · refine ⟨fun _ => 0, 1, ?_, fun j => ?_, fun _ => Nat.one_pos, fun j j' => ?_,
      fun c hc => ⟨⟨0, hn⟩, by change 0 = c; omega⟩, le_rfl, hn, fun x hx => ?_⟩
    · rw [Function.update_of_ne (by omega), h13]; norm_num
    · rw [Function.update_of_ne (by omega), hL j]; norm_num
    · simp
    · rw [Function.update_of_ne (by simp only [S] at hx; omega)]
  · rintro mf ⟨⟨lab, k, f13, fL, flt, fiff, fsurj, f1, fn, fk⟩, _⟩
    refine ⟨lab, k, f13, fL, flt, fun j j' => ?_, fsurj, f1, fn, fk⟩
    rw [fiff]
    exact ⟨fun h r => h r r.isLt, fun h r _ => h r⟩

private theorem spec_findReps {m n m' : ℕ} {inp mem : ℕ → ℝ} (hb : Base2 m n m' inp mem)
    (lab : Fin n → ℕ) {k : ℕ} (hlab : ∀ j, lab j < k) (hsurj : ∀ c < k, ∃ j, lab j = c)
    (hkn : k ≤ n)
    (hL : ∀ j : Fin n, mem (66 + m * n + 1 + m' * n + m' + j.val) = lab j) (h13 : mem 13 = k) :
    Spec findReps mem (k * 5 + n * 11 + 5) (fun mf => mf 27 = (k : ℝ) - 1 ∧
      (∃ rep : Fin k → Fin n, (∀ c, lab (rep c) = c) ∧
        ∀ c : Fin k, mf (66 + m * n + 1 + m' * n + m' + n + n + n + c.val) = (rep c : ℝ) + 1) ∧
      Keeps (fun x => x = 15 ∨ x = 16 ∨ (23 ≤ x ∧ x ≤ 27) ∨
        (66 + m * n + 1 + m' * n + m' + n + n + n ≤ x ∧
          x < 66 + m * n + 1 + m' * n + m' + n + n + n + n)) mem mf) := by
  have h0 := hb.1; have h1 := hb.2.1; have h7 := hb.2.2.2.2.2.1
  have h11 := hb.2.2.2.2.2.2.2.2.2.1; have h17 := hb.2.2.2.2.2.2.2.2.2.2.2.1
  set Lb := 66 + m * n + 1 + m' * n + m' with hLb
  set Rb := Lb + n + n + n with hRb
  let S : ℕ → Prop := fun x => x = 15 ∨ x = 16 ∨ (23 ≤ x ∧ x ≤ 27) ∨ (Rb ≤ x ∧ x < Rb + n)
  refine Spec.mono ?_ (by omega : 1 + (k * (2 + 3) + 2 + (n * (8 + 3) + 2)) ≤ k * 5 + n * 11 + 5)
    (fun _ h => h)
  refine Spec.seq (Spec.sub' 27 13 1 _) fun m₁ e₁ => ?_
  have k₁ : ∀ x, x ≠ 27 → m₁ x = mem x := fun x hx => by rw [e₁, Function.update_of_ne hx]
  have h27 : m₁ 27 = (k : ℝ) - 1 := by rw [e₁, Function.update_self, h13, h1]
  let C : ℕ → (ℕ → ℝ) → Prop := fun t mm =>
    (∀ c : Fin k, c.val < t → mm (Rb + c.val) = 0) ∧ Keeps S mem mm ∧ mm 27 = (k : ℝ) - 1
  refine Spec.seq (Spec.forLoop (i := 16) (lim := 27) (one := 1) k 2 C (by norm_num)
    (by norm_num) ?_ h27 (by rw [k₁ 1 (by omega)]; exact h1) ?_)
    fun m₂ ⟨⟨hC0, hCk, hC27⟩, _, _, _⟩ => ?_
  · intro t ht mm ⟨hCz, hCk, hC27⟩ hmt hml hmo
    refine Spec.mono ?_ (by norm_num : 1 + 1 ≤ 2) (fun _ h => h)
    refine Spec.seq (Spec.add' 23 17 16 _) fun mm₁ e₁ => ?_
    have a₁ : mm₁ 23 = ((Rb + t : ℕ) : ℝ) := by
      rw [e₁, Function.update_self, hCk 17 (by omega), h17, hmt]; simp only [hRb, hLb]
      push_cast; ring
    refine Spec.write' a₁ |>.mono le_rfl fun mf hf => ?_
    subst hf
    have e : ∀ x, x ≠ 23 → x ≠ Rb + t → Function.update mm₁ (Rb + t) (mm₁ 0) x = mm x := by
      intro x hx hx2; rw [Function.update_of_ne hx2, e₁, Function.update_of_ne hx]
    refine ⟨(by rw [e 16 (by omega) (by omega)]; exact hmt),
      (by rw [e 27 (by omega) (by omega)]; exact hml),
      (by rw [e 1 (by omega) (by omega)]; exact hmo), ?_, ?_, ?_⟩
    · intro u hu
      rw [Function.update_of_ne (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
      · rw [e _ (by omega) (by omega)]; exact hCz u hu
      · rw [hu, Function.update_self, e₁, Function.update_of_ne (by omega), hCk 0 (by omega), h0]
    · intro x hx
      simp only [S, not_or, not_and, not_lt] at hx
      rw [Function.update_of_ne hx.2.1]
      by_cases hx2 : x = Rb + t
      · exfalso; have := hx.2.2.2 (by omega); omega
      · rw [e x (by omega) hx2]; exact hCk x (by simp only [S, not_or, not_and, not_lt]; exact hx)
    · rw [Function.update_of_ne (by omega), e 27 (by omega) (by omega)]; exact hC27
  · exact ⟨fun u hu => absurd hu (Nat.not_lt_zero _), fun x hx => by
      rw [Function.update_of_ne (by simp only [S] at hx; omega), k₁ x (by
        simp only [S] at hx; omega)], by rw [Function.update_of_ne (by omega)]; exact h27⟩
  -- the first column of every class
  let F : ℕ → (ℕ → ℝ) → Prop := fun t mm =>
    (∀ c : Fin k, (mm (Rb + c.val) = 0 ∧ ∀ j : Fin n, j.val < t → lab j ≠ c.val) ∨
      (∃ j : Fin n, j.val < t ∧ lab j = c.val ∧ mm (Rb + c.val) = (j : ℝ) + 1)) ∧
      Keeps S mem mm ∧ mm 27 = (k : ℝ) - 1
  refine (Spec.forLoop (i := 15) (lim := 7) (one := 1) n 8 F (by norm_num) (by norm_num) ?_
    (by rw [hCk 7 (by omega)]; exact h7) (by rw [hCk 1 (by omega)]; exact h1) ?_).mono le_rfl ?_
  · intro t ht mm ⟨fR, fk, f27⟩ hmt hml hmo
    let jt : Fin n := ⟨t, ht⟩
    have hbm : Base2 m n m' inp mm := hb.of_eq fun x hx => fk x (by simp only [S]; omega)
    have lt := hlab jt
    refine Spec.mono ?_ (by omega : 1 + (1 + (1 + (1 + (max (1 + 1) 0 + 2)))) ≤ 8) (fun _ h => h)
    refine Spec.seq (Spec.add' 23 11 15 _) fun mm₁ e₁ => ?_
    have a₁ : mm₁ 23 = ((Lb + t : ℕ) : ℝ) := by
      rw [e₁, Function.update_self, fk 11 (by omega), h11, hmt]; simp only [hLb]; push_cast; ring
    refine Spec.seq (Spec.read' a₁) fun mm₂ e₂ => ?_
    refine Spec.seq (Spec.add' 24 24 17 _) fun mm₃ e₃ => ?_
    have a₃ : mm₃ 24 = ((Rb + lab jt : ℕ) : ℝ) := by
      rw [e₃, Function.update_self, e₂, Function.update_self, Function.update_of_ne (by omega),
        e₁, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        fk _ (by simp only [S]; omega), hL jt, fk 17 (by omega), h17]
      simp only [hRb, hLb]; push_cast; ring
    refine Spec.seq (Spec.read' a₃) fun mm₄ e₄ => ?_
    have k₄ : ∀ x, x ≠ 23 → x ≠ 24 → x ≠ 25 → mm₄ x = mm x := fun x h1' h2' h3' => by
      rw [e₄, Function.update_of_ne h3', e₃, Function.update_of_ne h2', e₂,
        Function.update_of_ne h2', e₁, Function.update_of_ne h1']
    have a₄ : mm₄ 25 = mm (Rb + lab jt) := by
      rw [e₄, Function.update_self, e₃, Function.update_of_ne (by omega), e₂,
        Function.update_of_ne (by omega), e₁, Function.update_of_ne (by omega)]
    have b24 : mm₄ 24 = ((Rb + lab jt : ℕ) : ℝ) := by
      rw [e₄, Function.update_of_ne (by omega)]; exact a₃
    let ct : Fin k := ⟨lab jt, lt⟩
    have fin : ∀ mf : ℕ → ℝ, (∀ x, x ≠ 23 → x ≠ 24 → x ≠ 25 → x ≠ 26 → x ≠ Rb + lab jt →
          mf x = mm x) →
        ((∃ j : Fin n, j.val < t + 1 ∧ lab j = lab jt ∧ mf (Rb + lab jt) = (j : ℝ) + 1)) →
        mf 15 = t ∧ mf 7 = (n : ℝ) - 1 ∧ mf 1 = 1 ∧ F (t + 1) (Function.update mf 15 ((t : ℝ) + 1))
        := by
      intro mf hmf hct
      refine ⟨by rw [hmf 15 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hmt,
        by rw [hmf 7 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hml,
        by rw [hmf 1 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hmo, ?_, ?_,
        ?_⟩
      · intro c
        by_cases hc : c = ct
        · subst hc
          right
          obtain ⟨j, hj, hjl, hjv⟩ := hct
          exact ⟨j, hj, hjl, by rw [Function.update_of_ne (by omega)]; exact hjv⟩
        · have hne : c.val ≠ lab jt := fun h => hc (Fin.ext h)
          rw [Function.update_of_ne (by omega), hmf _ (by omega) (by omega) (by omega) (by omega)
            (by omega)]
          rcases fR c with ⟨hz, hnot⟩ | ⟨j, hj, hjl, hjv⟩
          · left
            refine ⟨hz, fun j hj => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
            · exact hnot j hj
            · have : j = jt := Fin.ext hj
              subst this; exact fun h => hne h.symm
          · exact Or.inr ⟨j, by omega, hjl, hjv⟩
      · intro x hx
        simp only [S, not_or, not_and, not_lt] at hx
        have hxr : x ≠ Rb + lab jt := fun h => by have := hx.2.2.2 (by omega); omega
        rw [Function.update_of_ne (by omega), hmf x (by omega) (by omega) (by omega) (by omega)
          hxr]
        exact fk x (by simp only [S, not_or, not_and, not_lt]; exact hx)
      · rw [Function.update_of_ne (by omega), hmf 27 (by omega) (by omega) (by omega) (by omega)
          (by omega)]; exact f27
    refine Spec.ite (fun hle => ?_) (fun hlt => Spec.skip ?_)
    · rcases fR ct with ⟨hz, _⟩ | ⟨j, _, _, hjv⟩
      · refine Spec.seq (Spec.add' 26 15 1 _) fun mm₅ e₅ => ?_
        have c24 : mm₅ 24 = ((Rb + lab jt : ℕ) : ℝ) := by
          rw [e₅, Function.update_of_ne (by omega)]; exact b24
        refine Spec.write' c24 |>.mono le_rfl fun mf hf => ?_
        subst hf
        apply fin
        · intro x h1' h2' h3' h4' h5'
          rw [Function.update_of_ne h5', e₅, Function.update_of_ne h4', k₄ x h1' h2' h3']
        · refine ⟨jt, by simp [jt], rfl, ?_⟩
          rw [Function.update_self, e₅, Function.update_self, k₄ 15 (by omega) (by omega)
            (by omega), k₄ 1 (by omega) (by omega) (by omega), hmt, hmo]
      · exfalso
        rw [a₄, k₄ 0 (by omega) (by omega) (by omega), hbm.1] at hle
        have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        simp only [ct] at hjv
        rw [hjv] at hle; linarith
    · apply fin mm₄ (fun x h1' h2' h3' _ _ => k₄ x h1' h2' h3')
      rcases fR ct with ⟨hz, _⟩ | ⟨j, hj, hjl, hjv⟩
      · exfalso
        rw [a₄, k₄ 0 (by omega) (by omega) (by omega), hbm.1] at hlt
        simp only [ct] at hz
        rw [hz] at hlt; exact hlt le_rfl
      · exact ⟨j, by omega, hjl, by rw [k₄ _ (by omega) (by omega) (by omega)]; exact hjv⟩
  · refine ⟨fun c => Or.inl ⟨by rw [Function.update_of_ne (by omega)]; exact hC0 c c.isLt,
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩, fun x hx => ?_, ?_⟩
    · rw [Function.update_of_ne (by simp only [S] at hx; omega)]; exact hCk x hx
    · rw [Function.update_of_ne (by omega)]; exact hC27
  · rintro mf ⟨⟨fR, fk, f27⟩, _⟩
    refine ⟨f27, ?_, fk⟩
    have hex : ∀ c : Fin k, ∃ j : Fin n, lab j = c.val ∧ mf (Rb + c.val) = (j : ℝ) + 1 := by
      intro c
      rcases fR c with ⟨_, hnot⟩ | ⟨j, _, hjl, hjv⟩
      · obtain ⟨j, hj⟩ := hsurj c c.isLt
        exact absurd hj (hnot j j.isLt)
      · exact ⟨j, hjl, hjv⟩
    choose rep hrep hrepv using hex
    exact ⟨rep, hrep, hrepv⟩

private theorem spec_splitEntry {m n m' k : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {M' : Matrix (Fin m') (Fin n) Bool} {p : Fin m' → Fin m} {inp mem : ℕ → ℝ}
    (hin : In2 m n m' M M' p inp) (hb : Base2 m n m' inp mem) (rep : Fin k → Fin n)
    (hrep : ∀ c : Fin k, mem (66 + m * n + 1 + m' * n + m' + n + n + n + c.val) = (rep c : ℝ) + 1)
    {a d : ℕ} (hd : d ≠ 24 ∧ d ≠ 1 ∧ d ≠ 4 ∧ d ≠ 9 ∧ d ≠ 14 ∧ d < 64)
    {u : Fin k} {r : Fin m'} (hu : mem a = u) (hr : mem 14 = r) :
    Spec (iAdd 24 17 a ;; iRead 24 24 ;; iSub 24 24 1 ;; splitAddr d 14 24 ;; iRead d d) mem 8
      (fun mf => mf d = bv (M' r (rep u)) ∧ ∀ x, x ≠ 24 → x ≠ d → mf x = mem x) := by
  have h1 := hb.2.1; have h4 := hb.2.2.2.1; have h9 := hb.2.2.2.2.2.2.2.1
  have h17 := hb.2.2.2.2.2.2.2.2.2.2.2.1
  refine Spec.mono ?_ (by norm_num : 1 + (1 + (1 + (4 + 1))) ≤ 8) (fun _ h => h)
  refine Spec.seq (Spec.add' 24 17 a _) fun m₁ e₁ => ?_
  have a₁ : m₁ 24 = ((66 + m * n + 1 + m' * n + m' + n + n + n + u.val : ℕ) : ℝ) := by
    rw [e₁, Function.update_self, h17, hu]; push_cast; ring
  refine Spec.seq (Spec.read' a₁) fun m₂ e₂ => ?_
  refine Spec.seq (Spec.sub' 24 24 1 _) fun m₃ e₃ => ?_
  have k₃ : ∀ x, x ≠ 24 → m₃ x = mem x := fun x hx => by
    rw [e₃, Function.update_of_ne hx, e₂, Function.update_of_ne hx, e₁, Function.update_of_ne hx]
  have a₃ : m₃ 24 = (rep u).val := by
    rw [e₃, Function.update_self, e₂, Function.update_self, Function.update_of_ne (by omega), e₁,
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), hrep u, h1]; ring
  refine Spec.seq (spec_splitAddr (a := r) (b := rep u) (n := n) (σ := 66 + m * n)
    (by omega) (by rw [k₃ 14 (by omega)]; exact hr) (by rw [k₃ 4 (by omega)]; exact h4) a₃
    (by rw [k₃ 9 (by omega)]; exact h9) (by rw [k₃ 1 (by omega)]; exact h1) hd.2.2.2.1 hd.2.1)
    fun m₄ ⟨a₄, k₄⟩ => ?_
  refine Spec.read' a₄ |>.mono le_rfl fun mf hf => ?_
  subst hf
  refine ⟨?_, fun x hx hx2 => ?_⟩
  · have hb' : Base2 m n m' inp m₃ := hb.of_eq fun x hx => k₃ x (by unfold BaseReg2 at hx; omega)
    rw [Function.update_self, k₄ _ (by omega)]
    exact hin.splitEntry hb' r (rep u)
  · rw [Function.update_of_ne hx2, k₄ x hx2, k₃ x hx]

private theorem spec_cards {m n m' k : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {M' : Matrix (Fin m') (Fin n) Bool} {p : Fin m' → Fin m} {inp mem : ℕ → ℝ}
    (hin : In2 m n m' M M' p inp) (hb : Base2 m n m' inp mem) (rep : Fin k → Fin n)
    (hk : k ≤ n)
    (hrep : ∀ c : Fin k, mem (66 + m * n + 1 + m' * n + m' + n + n + n + c.val) = (rep c : ℝ) + 1)
    (h27 : mem 27 = (k : ℝ) - 1) :
    Spec cards mem (k * (m' * 12 + 9) + 2) (fun mf =>
      (∀ u : Fin k, mf (66 + m * n + 1 + m' * n + m' + n + n + n + n + u.val) =
        ((M'.colSupport (rep u)).card : ℝ)) ∧
      Keeps (fun x => x = 14 ∨ x = 16 ∨ x = 23 ∨ x = 24 ∨ x = 29 ∨ x = 31 ∨
        (66 + m * n + 1 + m' * n + m' + n + n + n + n ≤ x ∧
          x < 66 + m * n + 1 + m' * n + m' + n + n + n + n + n)) mem mf) := by
  have h0 := hb.1; have h1 := hb.2.1; have h8 := hb.2.2.2.2.2.2.1
  have h18 := hb.2.2.2.2.2.2.2.2.2.2.2.2.1
  set Rb := 66 + m * n + 1 + m' * n + m' + n + n + n with hRb
  set Cb := Rb + n with hCb
  let S : ℕ → Prop := fun x => x = 14 ∨ x = 16 ∨ x = 23 ∨ x = 24 ∨ x = 29 ∨ x = 31 ∨
    (Cb ≤ x ∧ x < Cb + n)
  let CC : (Fin m' → Bool) → ℕ → ℕ := fun col t =>
    (Finset.univ.filter fun r : Fin m' => r.val < t ∧ col r = true).card
  let J : ℕ → (ℕ → ℝ) → Prop := fun t mm =>
    (∀ u : Fin k, u.val < t → mm (Cb + u.val) = ((M'.colSupport (rep u)).card : ℝ)) ∧
      Keeps S mem mm
  refine (Spec.forLoop (i := 16) (lim := 27) (one := 1) k (m' * 12 + 6) J (by norm_num)
    (by norm_num) ?_ h27 h1 ?_).mono le_rfl ?_
  · intro t ht mm ⟨jC, jk⟩ hmt hml hmo
    let ut : Fin k := ⟨t, ht⟩
    have hbm : Base2 m n m' inp mm := hb.of_eq fun x hx => jk x (by unfold BaseReg2 at hx; omega)
    have hrepm : ∀ c : Fin k, mm (Rb + c.val) = (rep c : ℝ) + 1 := fun c => by
      rw [jk _ (by omega)]; exact hrep c
    refine Spec.mono ?_ (by omega : 1 + (m' * (9 + 3) + 2 + (1 + 1)) ≤ m' * 12 + 6)
      (fun _ h => h)
    refine Spec.seq (Spec.add' 31 0 0 _) fun mm₁ e₁ => ?_
    have k₁ : ∀ x, x ≠ 31 → mm₁ x = mm x := fun x hx => by rw [e₁, Function.update_of_ne hx]
    let I : ℕ → (ℕ → ℝ) → Prop := fun s mm' =>
      mm' 31 = (CC (fun r => M' r (rep ut)) s : ℝ) ∧ mm' 16 = t ∧
        ∀ x, x ≠ 14 → x ≠ 24 → x ≠ 29 → x ≠ 31 → mm' x = mm x
    refine Spec.seq (Spec.forLoop (i := 14) (lim := 8) (one := 1) m' 9 I (by norm_num)
      (by norm_num) ?_ (by rw [k₁ 8 (by omega), jk 8 (by omega)]; exact h8)
      (by rw [k₁ 1 (by omega)]; exact hmo) ?_) fun mm₂ ⟨⟨i31, i16, ik⟩, _, _, _⟩ => ?_
    · intro s hs mm' ⟨i31, i16, ik⟩ hms hml' hmo'
      let rs : Fin m' := ⟨s, hs⟩
      have hbx : ∀ x, BaseReg2 x ∨ (64 ≤ x ∧ x < 66 + m * n + 1 + m' * n + m') →
          x ≠ 14 ∧ x ≠ 24 ∧ x ≠ 29 ∧ x ≠ 31 := by
        intro x hx; unfold BaseReg2 at hx; omega
      have hb' : Base2 m n m' inp mm' := hbm.of_eq fun x hx =>
        ik x (hbx x hx).1 (hbx x hx).2.1 (hbx x hx).2.2.1 (hbx x hx).2.2.2
      refine Spec.mono ?_ (by norm_num : 8 + 1 ≤ 9) (fun _ h => h)
      refine Spec.seq (spec_splitEntry hin hb' rep (fun c => by
          rw [ik _ (by omega) (by omega) (by omega) (by omega)]; exact hrepm c)
        (a := 16) (d := 29) (by norm_num) (u := ut) (r := rs) i16 hms)
        fun mm₃ ⟨a₃, k₃⟩ => ?_
      refine Spec.add' 31 31 29 _ |>.mono le_rfl fun mf hf => ?_
      subst hf
      have kf : ∀ x, x ≠ 24 → x ≠ 29 → x ≠ 31 →
          Function.update mm₃ 31 (mm₃ 31 + mm₃ 29) x = mm' x := fun x h1' h2' h3' => by
        rw [Function.update_of_ne h3', k₃ x h1' h2']
      refine ⟨by rw [kf 14 (by omega) (by omega) (by omega)]; exact hms,
        by rw [kf 8 (by omega) (by omega) (by omega)]; exact hml',
        by rw [kf 1 (by omega) (by omega) (by omega)]; exact hmo', ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_self, a₃, k₃ 31 (by omega)
          (by omega), i31]
        have : CC (fun r => M' r (rep ut)) (s + 1) =
            CC (fun r => M' r (rep ut)) s + (M' rs (rep ut)).toNat := by
          simp only [CC]
          have hsplit : (Finset.univ.filter fun r : Fin m' => r.val < s + 1 ∧
              M' r (rep ut) = true) = (Finset.univ.filter fun r : Fin m' => r.val < s ∧
              M' r (rep ut) = true) ∪ (if M' rs (rep ut) = true then {rs} else ∅) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            constructor
            · rintro ⟨hr, hm⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | hr
              · exact Or.inl ⟨hr, hm⟩
              · have : r = rs := Fin.ext hr
                subst this; right; simp [hm]
            · rintro (⟨hr, hm⟩ | h)
              · exact ⟨by omega, hm⟩
              · split_ifs at h with hm
                · rw [Finset.mem_singleton] at h; subst h; exact ⟨by simp [rs], hm⟩
                · simp at h
          rw [hsplit, Finset.card_union_of_disjoint]
          · split_ifs with hm <;> simp [hm]
          · rw [Finset.disjoint_left]
            intro r hr hr'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            split_ifs at hr' with hm
            · rw [Finset.mem_singleton] at hr'; subst hr'; simp [rs] at hr
            · simp at hr'
        rw [this]; push_cast; simp [bv]
      · rw [Function.update_of_ne (by omega), kf 16 (by omega) (by omega) (by omega)]; exact i16
      · intro x h1' h2' h3' h4'
        rw [Function.update_of_ne h1', kf x h2' h3' h4']; exact ik x h1' h2' h3' h4'
    · refine ⟨?_, ?_, fun x hx _ _ h31 => by rw [Function.update_of_ne hx, k₁ x h31]⟩
      · rw [Function.update_of_ne (by omega), e₁, Function.update_self, jk 0 (by omega), h0]
        simp [CC]
      · rw [Function.update_of_ne (by omega), k₁ 16 (by omega)]; exact hmt
    -- storing the count
    have hcard : CC (fun r => M' r (rep ut)) m' = (M'.colSupport (rep ut)).card := by
      simp only [CC]
      congr 1
      ext r
      simp [Matrix.mem_colSupport]
    refine Spec.seq (Spec.add' 23 18 16 _) fun mm₃ e₃ => ?_
    have a₃ : mm₃ 23 = ((Cb + t : ℕ) : ℝ) := by
      rw [e₃, Function.update_self, ik 18 (by omega) (by omega) (by omega) (by omega),
        jk 18 (by omega), h18, i16]
      simp only [hCb, hRb]; push_cast; ring
    refine Spec.write' a₃ |>.mono le_rfl fun mf hf => ?_
    subst hf
    have kf : ∀ x, x ≠ 14 → x ≠ 23 → x ≠ 24 → x ≠ 29 → x ≠ 31 → x ≠ Cb + t →
        Function.update mm₃ (Cb + t) (mm₃ 31) x = mm x := fun x h1' h2' h3' h4' h5' h6' => by
      rw [Function.update_of_ne h6', e₃, Function.update_of_ne h2', ik x h1' h3' h4' h5']
    refine ⟨by rw [kf 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
               exact hmt,
      by rw [kf 27 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hml,
      by rw [kf 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hmo,
      ?_, ?_⟩
    · intro u hu
      rw [Function.update_of_ne (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
      · rw [kf _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact jC u hu
      · have : u = ut := Fin.ext hu
        subst this
        rw [Function.update_self, e₃, Function.update_of_ne (by omega), i31, hcard]
    · intro x hx
      simp only [S, not_or, not_and, not_lt] at hx
      rw [Function.update_of_ne (by omega), kf x (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun h => by have := hx.2.2.2.2.2.2 (by omega); omega)]
      exact jk x (by simp only [S, not_or, not_and, not_lt]; exact hx)
  · exact ⟨fun u hu => absurd hu (Nat.not_lt_zero _), fun x hx => by
      rw [Function.update_of_ne (by simp only [S] at hx; omega)]⟩
  · rintro mf ⟨⟨jC, jk⟩, _⟩
    exact ⟨fun u => jC u u.isLt, jk⟩

private theorem spec_subsetLoop {m n m' k : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {M' : Matrix (Fin m') (Fin n) Bool} {p : Fin m' → Fin m} {inp mem : ℕ → ℝ}
    (hin : In2 m n m' M M' p inp) (hb : Base2 m n m' inp mem) (rep : Fin k → Fin n)
    (hrep : ∀ c : Fin k, mem (66 + m * n + 1 + m' * n + m' + n + n + n + c.val) = (rep c : ℝ) + 1)
    {u v : Fin k} (hu : mem 16 = u) (hv : mem 20 = v) (h22 : mem 22 = 1) :
    Spec (forLoop 14 8 1 (splitEntryU ;; splitEntryV ;;
        Prog.ite 1 29 (Prog.ite 1 30 Prog.skip (iAdd 22 0 0)) Prog.skip)) mem (m' * 25 + 2)
      (fun mf => mf 22 = (if M'.colSupport (rep u) ⊆ M'.colSupport (rep v) then 1 else 0) ∧
        ∀ x, x ≠ 14 → x ≠ 22 → x ≠ 24 → x ≠ 29 → x ≠ 30 → mf x = mem x) := by
  have h0 := hb.1; have h1 := hb.2.1; have h8 := hb.2.2.2.2.2.2.1
  let P : ℕ → Prop := fun t => ∀ r : Fin m', r.val < t → M' r (rep u) = true →
    M' r (rep v) = true
  let I : ℕ → (ℕ → ℝ) → Prop := fun t mm =>
    mm 22 = (if P t then 1 else 0) ∧ ∀ x, x ≠ 14 → x ≠ 22 → x ≠ 24 → x ≠ 29 → x ≠ 30 →
      mm x = mem x
  refine (Spec.forLoop (i := 14) (lim := 8) (one := 1) m' 22 I (by norm_num) (by norm_num)
    ?_ h8 h1 ?_).mono le_rfl ?_
  · intro t ht mm ⟨i22, ik⟩ hmt hml hmo
    let rt : Fin m' := ⟨t, ht⟩
    have hbx : ∀ x, BaseReg2 x ∨ (64 ≤ x ∧ x < 66 + m * n + 1 + m' * n + m') →
        x ≠ 14 ∧ x ≠ 22 ∧ x ≠ 24 ∧ x ≠ 29 ∧ x ≠ 30 := by
      intro x hx; unfold BaseReg2 at hx; omega
    have hbm : Base2 m n m' inp mm := hb.of_eq fun x hx =>
      ik x (hbx x hx).1 (hbx x hx).2.1 (hbx x hx).2.2.1 (hbx x hx).2.2.2.1 (hbx x hx).2.2.2.2
    have hrepm : ∀ c : Fin k, mm (66 + m * n + 1 + m' * n + m' + n + n + n + c.val) =
        (rep c : ℝ) + 1 := by
      intro c; rw [ik _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hrep c
    have hu' : mm 16 = u := by
      rw [ik 16 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hu
    have hv' : mm 20 = v := by
      rw [ik 20 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hv
    have z0 : mm 0 = 0 := by
      rw [ik 0 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h0
    refine Spec.mono ?_ (by omega : 8 + (8 + (max (max 0 1 + 2) 0 + 2)) ≤ 22) (fun _ h => h)
    refine Spec.seq (spec_splitEntry hin hbm rep hrepm (a := 16) (d := 29) (by norm_num)
      (u := u) (r := rt) hu' hmt) fun mm₁ ⟨a₁, k₁⟩ => ?_
    have hb₁ : Base2 m n m' inp mm₁ := hbm.of_eq fun x hx =>
      k₁ x (hbx x hx).2.2.1 (hbx x hx).2.2.2.1
    have hrep₁ : ∀ c : Fin k, mm₁ (66 + m * n + 1 + m' * n + m' + n + n + n + c.val) =
        (rep c : ℝ) + 1 := by
      intro c; rw [k₁ _ (by omega) (by omega)]; exact hrepm c
    have hv₁ : mm₁ 20 = v := by rw [k₁ 20 (by omega) (by omega)]; exact hv'
    have ht₁ : mm₁ 14 = t := by rw [k₁ 14 (by omega) (by omega)]; exact hmt
    refine Spec.seq (spec_splitEntry hin hb₁ rep hrep₁ (a := 20) (d := 30) (by norm_num)
      (u := v) (r := rt) hv₁ ht₁) fun mm₂ ⟨a₂, k₂⟩ => ?_
    have k₂' : ∀ x, x ≠ 24 → x ≠ 29 → x ≠ 30 → mm₂ x = mm x := fun x h1' h2' h3' => by
      rw [k₂ x h1' h3', k₁ x h1' h2']
    have e1 : mm₂ 1 = 1 := by rw [k₂' 1 (by omega) (by omega) (by omega)]; exact hmo
    have e29 : mm₂ 29 = bv (M' rt (rep u)) := by rw [k₂ 29 (by omega) (by omega)]; exact a₁
    have hstep : P (t + 1) ↔ P t ∧ (M' rt (rep u) = true → M' rt (rep v) = true) := by
      constructor
      · intro h; exact ⟨fun r hr => h r (by omega), h rt (by simp [rt])⟩
      · rintro ⟨h, h'⟩ r hr
        rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | hr
        · exact h r hr
        · have : r = rt := Fin.ext hr
          subst this; exact h'
    have fin : ∀ mf : ℕ → ℝ, (∀ x, x ≠ 22 → mf x = mm₂ x) →
        mf 22 = (if P (t + 1) then 1 else 0) →
        mf 14 = t ∧ mf 8 = (m' : ℝ) - 1 ∧ mf 1 = 1 ∧
          I (t + 1) (Function.update mf 14 ((t : ℝ) + 1)) := by
      intro mf hmf hf22
      refine ⟨by rw [hmf 14 (by omega), k₂' 14 (by omega) (by omega) (by omega)]; exact hmt,
        by rw [hmf 8 (by omega), k₂' 8 (by omega) (by omega) (by omega)]; exact hml,
        by rw [hmf 1 (by omega)]; exact e1, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega)]; exact hf22
      · intro x h1' h2' h3' h4' h5'
        rw [Function.update_of_ne h1', hmf x h2', k₂' x h3' h4' h5']
        exact ik x h1' h2' h3' h4' h5'
    have old22 : mm₂ 22 = (if P t then 1 else 0) := by
      rw [k₂' 22 (by omega) (by omega) (by omega)]; exact i22
    refine Spec.ite (fun hle => Spec.ite (fun hle' => Spec.skip ?_) (fun hlt => Spec.add ?_))
      (fun hlt => Spec.skip ?_)
    · apply fin mm₂ (fun _ _ => rfl)
      rw [e1, a₂, one_le_bv] at hle'
      rw [old22]
      have : P (t + 1) ↔ P t := by rw [hstep]; exact ⟨fun h => h.1, fun h => ⟨h, fun _ => hle'⟩⟩
      simp only [this]
    · apply fin _ (fun x hx => Function.update_of_ne hx _ _)
      rw [e1, a₂, one_le_bv] at hlt
      rw [e1, e29, one_le_bv] at hle
      have : ¬ P (t + 1) := fun h => hlt ((hstep.1 h).2 hle)
      rw [Function.update_self, k₂' 0 (by omega) (by omega) (by omega), z0]
      simp only [this, ↓reduceIte]; norm_num
    · apply fin mm₂ (fun _ _ => rfl)
      rw [e1, e29, one_le_bv, Bool.not_eq_true] at hlt
      rw [old22]
      have : P (t + 1) ↔ P t := by
        rw [hstep]; exact ⟨fun h => h.1, fun h => ⟨h, fun h' => absurd h' (by simp [hlt])⟩⟩
      simp only [this]
  · refine ⟨?_, fun x hx _ _ _ _ => Function.update_of_ne hx _ _⟩
    rw [Function.update_of_ne (by omega), h22]
    simp [P]
  · rintro mf ⟨⟨f22, fk⟩, _⟩
    refine ⟨?_, fk⟩
    rw [f22]
    have : P m' ↔ M'.colSupport (rep u) ⊆ M'.colSupport (rep v) := by
      constructor
      · intro h r hr
        rw [Matrix.mem_colSupport] at hr ⊢
        exact h r r.isLt hr
      · intro h r _ hr
        exact Matrix.mem_colSupport.1 (h (Matrix.mem_colSupport.2 hr))
    simp only [this]

/-- The parent pointer `ptr` of class `u` names the least proper superset of `S u` among the
sets `S v`, when `S u` is nonempty and has one, and is `0` otherwise. -/
private def PtrOK {m' k : ℕ} (S : Fin k → Finset (Fin m')) (u : Fin k) (ptr : ℕ) : Prop :=
  (ptr = 0 ∧ (S u = ∅ ∨ ∀ v, ¬ S u ⊂ S v)) ∨
    (∃ v : Fin k, ptr = v.val + 1 ∧ (S u).Nonempty ∧ S u ⊂ S v ∧
      ∀ v', S u ⊂ S v' → (S v).card ≤ (S v').card)

private theorem ssubset_iff_card {α : Type*} {s t : Finset α} :
    s ⊂ t ↔ s ⊆ t ∧ s.card < t.card := by
  constructor
  · intro h; exact ⟨h.subset, Finset.card_lt_card h⟩
  · rintro ⟨h, hc⟩
    exact Finset.ssubset_iff_subset_ne.2 ⟨h, fun he => by rw [he] at hc; exact lt_irrefl _ hc⟩

/-- The scan of the parents of class `mem 16`. -/
private abbrev parentScan : Prog :=
  forLoop 20 27 1 (
    iAdd 23 18 20 ;; iRead 34 23 ;; iAdd 35 33 1 ;;
    Prog.ite 35 34 (
      iAdd 22 1 0 ;;
      forLoop 14 8 1 (splitEntryU ;; splitEntryV ;;
        Prog.ite 1 29 (Prog.ite 1 30 Prog.skip (iAdd 22 0 0)) Prog.skip) ;;
      Prog.ite 1 22 (
        Prog.ite 32 0 (iAdd 32 20 1 ;; iAdd 36 34 0)
          (Prog.ite 36 34 Prog.skip (iAdd 32 20 1 ;; iAdd 36 34 0))) Prog.skip) Prog.skip)

private theorem spec_parentScan {m n m' k : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {M' : Matrix (Fin m') (Fin n) Bool} {p : Fin m' → Fin m} {inp mem : ℕ → ℝ}
    (hin : In2 m n m' M M' p inp) (hb : Base2 m n m' inp mem) (rep : Fin k → Fin n)
    (hrep : ∀ c : Fin k, mem (66 + m * n + 1 + m' * n + m' + n + n + n + c.val) = (rep c : ℝ) + 1)
    (hcard : ∀ c : Fin k, mem (66 + m * n + 1 + m' * n + m' + n + n + n + n + c.val) =
      ((M'.colSupport (rep c)).card : ℝ))
    (h27 : mem 27 = (k : ℝ) - 1) {u : Fin k} (hu : mem 16 = u) (h32 : mem 32 = 0)
    (h33 : mem 33 = ((M'.colSupport (rep u)).card : ℝ)) (hne : (M'.colSupport (rep u)).Nonempty) :
    Spec parentScan mem (k * (m' * 25 + 25) + 2) (fun mf =>
      (∃ q : ℕ, mf 32 = q ∧ PtrOK (fun c => M'.colSupport (rep c)) u q) ∧
      ∀ x, x ≠ 14 → x ≠ 20 → x ≠ 22 → x ≠ 23 → x ≠ 24 → x ≠ 29 → x ≠ 30 → x ≠ 32 → x ≠ 34 →
        x ≠ 35 → x ≠ 36 → mf x = mem x) := by
  have h0 := hb.1; have h1 := hb.2.1; have h18 := hb.2.2.2.2.2.2.2.2.2.2.2.2.1
  set S : Fin k → Finset (Fin m') := fun c => M'.colSupport (rep c) with hS
  set Cb := 66 + m * n + 1 + m' * n + m' + n + n + n + n with hCb
  let Fr : (ℕ → ℝ) → Prop := fun mm => ∀ x, x ≠ 14 → x ≠ 20 → x ≠ 22 → x ≠ 23 → x ≠ 24 →
    x ≠ 29 → x ≠ 30 → x ≠ 32 → x ≠ 34 → x ≠ 35 → x ≠ 36 → mm x = mem x
  let B : ℕ → (ℕ → ℝ) → Prop := fun t mm =>
    ((mm 32 = 0 ∧ ∀ v : Fin k, v.val < t → ¬ S u ⊂ S v) ∨
      (∃ v0 : Fin k, v0.val < t ∧ mm 32 = (v0 : ℝ) + 1 ∧ S u ⊂ S v0 ∧
        mm 36 = ((S v0).card : ℝ) ∧ ∀ v : Fin k, v.val < t → S u ⊂ S v →
          (S v0).card ≤ (S v).card)) ∧ Fr mm
  have hFr : ∀ mm, Fr mm → Base2 m n m' inp mm := fun mm h => hb.of_eq fun x hx => by
    unfold BaseReg2 at hx
    exact h x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  refine (Spec.forLoop (i := 20) (lim := 27) (one := 1) k (m' * 25 + 22) B (by norm_num)
    (by norm_num) ?_ h27 h1 ?_).mono le_rfl ?_
  · intro t ht mm ⟨hB, hfr⟩ hmt hml hmo
    let vt : Fin k := ⟨t, ht⟩
    have hbm := hFr mm hfr
    have g : ∀ x, x ≠ 14 → x ≠ 20 → x ≠ 22 → x ≠ 23 → x ≠ 24 → x ≠ 29 → x ≠ 30 → x ≠ 32 →
        x ≠ 34 → x ≠ 35 → x ≠ 36 → mm x = mem x := hfr
    have m33 : mm 33 = ((S u).card : ℝ) := by
      rw [g 33 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)]; exact h33
    have m16 : mm 16 = u := by
      rw [g 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)]; exact hu
    refine Spec.mono ?_ (by omega : 1 + (1 + (1 + (max (1 + (m' * 25 + 2 + (max (max (1 + 1) (max
        0 (1 + 1) + 2) + 2) 0 +
      2))) 0 + 2))) ≤ m' * 25 + 22) (fun _ h => h)
    refine Spec.seq (Spec.add' 23 18 20 _) fun mm₁ e₁ => ?_
    have a₁ : mm₁ 23 = ((Cb + t : ℕ) : ℝ) := by
      rw [e₁, Function.update_self, hbm.2.2.2.2.2.2.2.2.2.2.2.2.1, hmt]
      simp only [hCb]; push_cast; ring
    refine Spec.seq (Spec.read' a₁) fun mm₂ e₂ => ?_
    refine Spec.seq (Spec.add' 35 33 1 _) fun mm₃ e₃ => ?_
    have k₃ : ∀ x, x ≠ 23 → x ≠ 34 → x ≠ 35 → mm₃ x = mm x := fun x h1' h2' h3' => by
      rw [e₃, Function.update_of_ne h3', e₂, Function.update_of_ne h2', e₁,
        Function.update_of_ne h1']
    have a34 : mm₃ 34 = ((S vt).card : ℝ) := by
      rw [e₃, Function.update_of_ne (by omega), e₂, Function.update_self, e₁,
        Function.update_of_ne (by omega), g _ (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hcard vt
    have a35 : mm₃ 35 = ((S u).card : ℝ) + 1 := by
      rw [e₃, Function.update_self, e₂, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), e₁, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), m33, hmo]
    -- the conclusion from the final memory of the step
    have fin : ∀ mf : ℕ → ℝ, (∀ x, x ≠ 14 → x ≠ 22 → x ≠ 23 → x ≠ 24 → x ≠ 29 → x ≠ 30 →
          x ≠ 32 → x ≠ 34 → x ≠ 35 → x ≠ 36 → mf x = mm x) →
        ((mf 32 = 0 ∧ ∀ v : Fin k, v.val < t + 1 → ¬ S u ⊂ S v) ∨
          (∃ v0 : Fin k, v0.val < t + 1 ∧ mf 32 = (v0 : ℝ) + 1 ∧ S u ⊂ S v0 ∧
            mf 36 = ((S v0).card : ℝ) ∧ ∀ v : Fin k, v.val < t + 1 → S u ⊂ S v →
              (S v0).card ≤ (S v).card)) →
        mf 20 = t ∧ mf 27 = (k : ℝ) - 1 ∧ mf 1 = 1 ∧
          B (t + 1) (Function.update mf 20 ((t : ℝ) + 1)) := by
      intro mf hmf hB'
      refine ⟨by rw [hmf 20 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]; exact hmt,
        by rw [hmf 27 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]; exact hml,
        by rw [hmf 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]; exact hmo, ?_, ?_⟩
      · rcases hB' with ⟨z, hz⟩ | ⟨v0, hv0, hv, hs, hc, hmin⟩
        · exact Or.inl ⟨by rw [Function.update_of_ne (by omega)]; exact z, hz⟩
        · exact Or.inr ⟨v0, hv0, by rw [Function.update_of_ne (by omega)]; exact hv, hs,
            by rw [Function.update_of_ne (by omega)]; exact hc, hmin⟩
      · intro x h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' h11'
        rw [Function.update_of_ne h2', hmf x h1' h3' h4' h5' h6' h7' h8' h9' h10' h11']
        exact hfr x h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' h11'
    have hsplit : ∀ v : Fin k, v.val < t + 1 → (v.val < t ∨ v = vt) := fun v hv => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h | h
      · exact Or.inl h
      · exact Or.inr (Fin.ext h)
    refine Spec.ite (fun hle => ?_) (fun hlt => Spec.skip ?_)
    · -- `S vt` is larger than `S u`: test the inclusion
      rw [a35, a34] at hle
      have hlt' : (S u).card < (S vt).card := by
        have : ((S u).card : ℝ) + 1 ≤ (S vt).card := hle
        exact_mod_cast (show ((S u).card : ℝ) < (S vt).card by linarith)
      refine Spec.seq (Spec.add' 22 1 0 _) fun mm₄ e₄ => ?_
      have k₄ : ∀ x, x ≠ 22 → x ≠ 23 → x ≠ 34 → x ≠ 35 → mm₄ x = mm x := fun x h1' h2' h3' h4' =>
        by rw [e₄, Function.update_of_ne h1', k₃ x h2' h3' h4']
      have hb₄ : Base2 m n m' inp mm₄ := hbm.of_eq fun x hx => by
        unfold BaseReg2 at hx; exact k₄ x (by omega) (by omega) (by omega) (by omega)
      have r₄ : ∀ c : Fin k, mm₄ (66 + m * n + 1 + m' * n + m' + n + n + n + c.val) =
          (rep c : ℝ) + 1 := by
        intro c
        rw [k₄ _ (by omega) (by omega) (by omega) (by omega), g _ (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)]
        exact hrep c
      have u₄ : mm₄ 16 = u := by
        rw [k₄ 16 (by omega) (by omega) (by omega) (by omega)]; exact m16
      have v₄ : mm₄ 20 = vt := by
        rw [k₄ 20 (by omega) (by omega) (by omega) (by omega)]; exact hmt
      have one₄ : mm₄ 22 = 1 := by
        rw [e₄, Function.update_self, k₃ 1 (by omega) (by omega) (by omega), k₃ 0 (by omega)
          (by omega) (by omega), hmo, hbm.1]; ring
      refine Spec.seq (spec_subsetLoop hin hb₄ rep r₄ u₄ v₄ one₄) fun mm₅ ⟨s22, k₅⟩ => ?_
      have k₅' : ∀ x, x ≠ 14 → x ≠ 22 → x ≠ 23 → x ≠ 24 → x ≠ 29 → x ≠ 30 → x ≠ 34 →
          x ≠ 35 → mm₅ x = mm x := fun x h1' h2' h3' h4' h5' h6' h7' h8' => by
        rw [k₅ x h1' h2' h4' h5' h6', k₄ x h2' h3' h7' h8']
      have e1 : mm₅ 1 = 1 := by
        rw [k₅' 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)]; exact hmo
      have e0 : mm₅ 0 = 0 := by
        rw [k₅' 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)]; exact hbm.1
      have e34 : mm₅ 34 = ((S vt).card : ℝ) := by
        rw [k₅ 34 (by omega) (by omega) (by omega) (by omega) (by omega), e₄,
          Function.update_of_ne (by omega)]; exact a34
      have e20 : mm₅ 20 = t := by
        rw [k₅ 20 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact v₄
      have e32 : mm₅ 32 = mm 32 := k₅' 32 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      have e36 : mm₅ 36 = mm 36 := k₅' 36 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      have fin' : ∀ mf : ℕ → ℝ, (∀ x, x ≠ 32 → x ≠ 36 → mf x = mm₅ x) →
          ((mf 32 = 0 ∧ ∀ v : Fin k, v.val < t + 1 → ¬ S u ⊂ S v) ∨
            (∃ v0 : Fin k, v0.val < t + 1 ∧ mf 32 = (v0 : ℝ) + 1 ∧ S u ⊂ S v0 ∧
              mf 36 = ((S v0).card : ℝ) ∧ ∀ v : Fin k, v.val < t + 1 → S u ⊂ S v →
                (S v0).card ≤ (S v).card)) →
          mf 20 = t ∧ mf 27 = (k : ℝ) - 1 ∧ mf 1 = 1 ∧
            B (t + 1) (Function.update mf 20 ((t : ℝ) + 1)) := fun mf hmf =>
        fin mf fun x h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' => by
          rw [hmf x h7' h10', k₅' x h1' h2' h3' h4' h5' h6' h8' h9']
      -- the new best, with its size
      have take : ∀ mf : ℕ → ℝ, (∀ x, x ≠ 32 → x ≠ 36 → mf x = mm₅ x) →
          mf 32 = (t : ℝ) + 1 → mf 36 = ((S vt).card : ℝ) → S u ⊂ S vt →
          (∀ v : Fin k, v.val < t → S u ⊂ S v → (S vt).card ≤ (S v).card) →
          mf 20 = t ∧ mf 27 = (k : ℝ) - 1 ∧ mf 1 = 1 ∧
            B (t + 1) (Function.update mf 20 ((t : ℝ) + 1)) := by
        intro mf hmf f32 f36 hs hmin
        refine fin' mf hmf (Or.inr ⟨vt, by simp [vt], f32, hs, f36, fun v hv hsv => ?_⟩)
        rcases hsplit v hv with h | h
        · exact hmin v h hsv
        · rw [h]
      have takeSpec : S u ⊂ S vt → (∀ v : Fin k, v.val < t → S u ⊂ S v →
          (S vt).card ≤ (S v).card) →
          Spec (iAdd 32 20 1 ;; iAdd 36 34 0) mm₅ (1 + 1)
            (fun mf => mf 20 = t ∧ mf 27 = (k : ℝ) - 1 ∧ mf 1 = 1 ∧
              B (t + 1) (Function.update mf 20 ((t : ℝ) + 1))) := by
        intro hs hmin
        refine Spec.seq (Spec.add' 32 20 1 _) fun n₁ f₁ => ?_
        refine Spec.add' 36 34 0 _ |>.mono le_rfl fun nf hf => ?_
        subst hf f₁
        apply take
        · intro x h1' h2'; rw [Function.update_of_ne h2', Function.update_of_ne h1']
        · rw [Function.update_of_ne (by omega), Function.update_self, e20, e1]
        · rw [Function.update_self, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), e34, e0]; ring
        · exact hs
        · exact hmin
      refine Spec.ite (fun hle' => ?_) (fun hlt' => Spec.skip ?_)
      · -- `S u ⊆ S vt`, so `S vt` is a proper superset
        have hsub : S u ⊆ S vt := by
          rw [s22, e1] at hle'
          by_contra h
          simp only [S, h, ↓reduceIte] at hle'
          norm_num at hle'
        have hs : S u ⊂ S vt := ssubset_iff_card.2 ⟨hsub, hlt'⟩
        rcases hB with ⟨z, hz⟩ | ⟨v0, hv0, hv, hs0, hc, hmin⟩
        · refine Spec.ite (fun _ => takeSpec hs (fun v hv hsv => absurd hsv (hz v hv)))
            (fun hlt'' => absurd (by rw [e32, z, e0]) hlt'')
        · refine Spec.ite (fun hle'' => absurd hle'' (by
            rw [e32, hv, e0]; exact not_le.2 (by positivity)))
            (fun _ => Spec.ite (fun hle₃ => Spec.skip ?_) (fun hlt₃ => takeSpec hs ?_))
          · apply fin' mm₅ (fun _ _ _ => rfl)
            refine Or.inr ⟨v0, by omega, by rw [e32]; exact hv, hs0, by rw [e36]; exact hc,
              fun v hv' hsv => ?_⟩
            rcases hsplit v hv' with h | h
            · exact hmin v h hsv
            · rw [h]
              rw [e36, hc, e34] at hle₃
              exact_mod_cast hle₃
          · intro v hv' hsv
            rw [e36, hc, e34] at hlt₃
            have : (S vt).card < (S v0).card := by exact_mod_cast (not_le.1 hlt₃)
            exact this.le.trans (hmin v hv' hsv)
      · -- not included
        have hns : ¬ S u ⊂ S vt := by
          intro h
          rw [s22, e1] at hlt'
          simp only [S, h.subset, ↓reduceIte] at hlt'
          exact hlt' le_rfl
        apply fin' mm₅ (fun _ _ _ => rfl)
        rcases hB with ⟨z, hz⟩ | ⟨v0, hv0, hv, hs0, hc, hmin⟩
        · refine Or.inl ⟨by rw [e32]; exact z, fun v hv => ?_⟩
          rcases hsplit v hv with h | h
          · exact hz v h
          · rw [h]; exact hns
        · refine Or.inr ⟨v0, by omega, by rw [e32]; exact hv, hs0, by rw [e36]; exact hc,
            fun v hv' hsv => ?_⟩
          rcases hsplit v hv' with h | h
          · exact hmin v h hsv
          · rw [h] at hsv; exact absurd hsv hns
    · -- `S vt` is not larger than `S u`: no proper superset
      rw [a35, a34] at hlt
      have hns : ¬ S u ⊂ S vt := by
        intro h
        have := Finset.card_lt_card h
        apply hlt
        have : ((S u).card : ℝ) + 1 ≤ (S vt).card := by exact_mod_cast this
        exact this
      apply fin mm₃ (fun x _ _ h3' _ _ _ _ h8' h9' _ => k₃ x h3' h8' h9')
      rcases hB with ⟨z, hz⟩ | ⟨v0, hv0, hv, hs0, hc, hmin⟩
      · refine Or.inl ⟨by rw [k₃ 32 (by omega) (by omega) (by omega)]; exact z, fun v hv => ?_⟩
        rcases hsplit v hv with h | h
        · exact hz v h
        · rw [h]; exact hns
      · refine Or.inr ⟨v0, by omega, by rw [k₃ 32 (by omega) (by omega) (by omega)]; exact hv,
          hs0, by rw [k₃ 36 (by omega) (by omega) (by omega)]; exact hc, fun v hv' hsv => ?_⟩
        rcases hsplit v hv' with h | h
        · exact hmin v h hsv
        · rw [h] at hsv; exact absurd hsv hns
  · refine ⟨Or.inl ⟨by rw [Function.update_of_ne (by omega)]; exact h32,
      fun v hv => absurd hv (Nat.not_lt_zero _)⟩, fun x _ hx _ _ _ _ _ _ _ _ _ =>
        Function.update_of_ne hx _ _⟩
  · rintro mf ⟨⟨hB, hfr⟩, _⟩
    refine ⟨?_, hfr⟩
    rcases hB with ⟨z, hz⟩ | ⟨v0, _, hv, hs0, _, hmin⟩
    · exact ⟨0, by rw [z]; simp, Or.inl ⟨rfl, Or.inr fun v => hz v v.isLt⟩⟩
    · exact ⟨v0.val + 1, by rw [hv]; push_cast; ring,
        Or.inr ⟨v0, rfl, hne, hs0, fun v' hv' => hmin v' v'.isLt hv'⟩⟩

private theorem spec_parents {m n m' k : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {M' : Matrix (Fin m') (Fin n) Bool} {p : Fin m' → Fin m} {inp mem : ℕ → ℝ}
    (hin : In2 m n m' M M' p inp) (hb : Base2 m n m' inp mem) (rep : Fin k → Fin n)
    (hk : k ≤ n)
    (hrep : ∀ c : Fin k, mem (66 + m * n + 1 + m' * n + m' + n + n + n + c.val) = (rep c : ℝ) + 1)
    (hcard : ∀ c : Fin k, mem (66 + m * n + 1 + m' * n + m' + n + n + n + n + c.val) =
      ((M'.colSupport (rep c)).card : ℝ))
    (h27 : mem 27 = (k : ℝ) - 1) :
    Spec parents mem (k * (k * (m' * 25 + 25) + 12) + 2) (fun mf =>
      (∀ u : Fin k, ∃ q : ℕ, mf (66 + m * n + 1 + m' * n + m' + n + n + n + n + n + u.val) = q ∧
        PtrOK (fun c => M'.colSupport (rep c)) u q) ∧
      Keeps (fun x => x = 14 ∨ x = 16 ∨ x = 20 ∨ x = 22 ∨ x = 23 ∨ x = 24 ∨ x = 29 ∨ x = 30 ∨
        (32 ≤ x ∧ x ≤ 36) ∨
        (66 + m * n + 1 + m' * n + m' + n + n + n + n + n ≤ x ∧
          x < 66 + m * n + 1 + m' * n + m' + n + n + n + n + n + n)) mem mf) := by
  have h0 := hb.1; have h1 := hb.2.1; have h18 := hb.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h37 := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set S : Fin k → Finset (Fin m') := fun c => M'.colSupport (rep c) with hS
  set Cb := 66 + m * n + 1 + m' * n + m' + n + n + n + n with hCb
  set Pb := Cb + n with hPb
  let SS : ℕ → Prop := fun x => x = 14 ∨ x = 16 ∨ x = 20 ∨ x = 22 ∨ x = 23 ∨ x = 24 ∨ x = 29 ∨
    x = 30 ∨ (32 ≤ x ∧ x ≤ 36) ∨ (Pb ≤ x ∧ x < Pb + n)
  let J : ℕ → (ℕ → ℝ) → Prop := fun t mm =>
    (∀ u : Fin k, u.val < t → ∃ q : ℕ, mm (Pb + u.val) = q ∧ PtrOK S u q) ∧ Keeps SS mem mm
  refine (Spec.forLoop (i := 16) (lim := 27) (one := 1) k (k * (m' * 25 + 25) + 9) J
    (by norm_num) (by norm_num) ?_ h27 h1 ?_).mono le_rfl ?_
  · intro t ht mm ⟨jP, jk⟩ hmt hml hmo
    let ut : Fin k := ⟨t, ht⟩
    have hbm : Base2 m n m' inp mm := hb.of_eq fun x hx => jk x (by
      simp only [SS]; unfold BaseReg2 at hx; omega)
    refine Spec.mono ?_ (by omega : 1 + (1 + (1 + (max (k * (m' * 25 + 25) + 2) 0 + 2 +
      (1 + 1)))) ≤ k * (m' * 25 + 25) + 9) (fun _ h => h)
    refine Spec.seq (Spec.add' 32 0 0 _) fun mm₁ e₁ => ?_
    refine Spec.seq (Spec.add' 23 18 16 _) fun mm₂ e₂ => ?_
    have a₂ : mm₂ 23 = ((Cb + t : ℕ) : ℝ) := by
      rw [e₂, Function.update_self, e₁, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hbm.2.2.2.2.2.2.2.2.2.2.2.2.1, hmt]
      simp only [hCb]; push_cast; ring
    refine Spec.seq (Spec.read' a₂) fun mm₃ e₃ => ?_
    have k₃ : ∀ x, x ≠ 23 → x ≠ 32 → x ≠ 33 → mm₃ x = mm x := fun x h1' h2' h3' => by
      rw [e₃, Function.update_of_ne h3', e₂, Function.update_of_ne h1', e₁,
        Function.update_of_ne h2']
    have hb₃ : Base2 m n m' inp mm₃ := hbm.of_eq fun x hx => by
      unfold BaseReg2 at hx; exact k₃ x (by omega) (by omega) (by omega)
    have c33 : mm₃ 33 = ((S ut).card : ℝ) := by
      rw [e₃, Function.update_self, e₂, Function.update_of_ne (by omega), e₁,
        Function.update_of_ne (by omega), jk _ (by simp only [SS]; omega)]
      exact hcard ut
    have c32 : mm₃ 32 = 0 := by
      rw [e₃, Function.update_of_ne (by omega), e₂, Function.update_of_ne (by omega), e₁,
        Function.update_self, hbm.1]; ring
    have c16 : mm₃ 16 = ut := by rw [k₃ 16 (by omega) (by omega) (by omega)]; exact hmt
    have cR : ∀ c : Fin k, mm₃ (66 + m * n + 1 + m' * n + m' + n + n + n + c.val) =
        (rep c : ℝ) + 1 := fun c => by
      rw [k₃ _ (by omega) (by omega) (by omega), jk _ (by simp only [SS]; omega)]; exact hrep c
    have cC : ∀ c : Fin k, mm₃ (Cb + c.val) = ((S c).card : ℝ) := fun c => by
      rw [k₃ _ (by omega) (by omega) (by omega), jk _ (by simp only [SS]; omega)]; exact hcard c
    have c27 : mm₃ 27 = (k : ℝ) - 1 := by rw [k₃ 27 (by omega) (by omega) (by omega)]; exact hml
    refine Spec.seq (Q := fun mf => (∃ q : ℕ, mf 32 = q ∧ PtrOK S ut q) ∧
        ∀ x, x ≠ 14 → x ≠ 20 → x ≠ 22 → x ≠ 23 → x ≠ 24 → x ≠ 29 → x ≠ 30 → x ≠ 32 →
          x ≠ 34 → x ≠ 35 → x ≠ 36 → mf x = mm₃ x)
      (Spec.ite (fun hle => ?_) (fun hlt => Spec.skip ?_)) fun mm₄ ⟨⟨q, hq, hpq⟩, k₄⟩ => ?_
    · have hne : (S ut).Nonempty := by
        rw [c33, hb₃.2.1] at hle
        rw [← Finset.card_pos]; exact_mod_cast hle
      exact spec_parentScan hin hb₃ rep cR cC c27 c16 c32 c33 hne
    · refine ⟨⟨0, by rw [c32]; simp, Or.inl ⟨rfl, Or.inl ?_⟩⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ =>
        rfl⟩
      rw [c33, hb₃.2.1] at hlt
      rw [← Finset.card_eq_zero]
      have : ((S ut).card : ℝ) < 1 := not_le.1 hlt
      have : (S ut).card < 1 := by exact_mod_cast this
      omega
    · refine Spec.seq (Spec.add' 23 37 16 _) fun mm₅ e₅ => ?_
      have a₅ : mm₅ 23 = ((Pb + t : ℕ) : ℝ) := by
        rw [e₅, Function.update_self, k₄ 37 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          k₄ 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega), hb₃.2.2.2.2.2.2.2.2.2.2.2.2.2.1, c16]
        simp only [hPb, hCb]; push_cast; ring
      refine Spec.write' a₅ |>.mono le_rfl fun mf hf => ?_
      subst hf
      have kf : ∀ x, ¬ SS x → Function.update mm₅ (Pb + t) (mm₅ 32) x = mm x := by
        intro x hx
        simp only [SS, not_or, not_and, not_le, not_lt] at hx
        rw [Function.update_of_ne (fun h => by have := hx.2.2.2.2.2.2.2.2.2 (by omega); omega),
          e₅, Function.update_of_ne (by omega), k₄ x (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega), k₃ x (by omega) (by omega) (by omega)]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), e₅, Function.update_of_ne (by omega),
          k₄ 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]; exact c16
      · rw [kf 27 (by simp only [SS]; omega)]; exact hml
      · rw [kf 1 (by simp only [SS]; omega)]; exact hmo
      · intro u hu
        rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
        · obtain ⟨q', hq', hpq'⟩ := jP u hu
          refine ⟨q', ?_, hpq'⟩
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), e₅,
            Function.update_of_ne (by omega), k₄ _ (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            k₃ _ (by omega) (by omega) (by omega)]
          exact hq'
        · have : u = ut := Fin.ext hu
          subst this
          refine ⟨q, ?_, hpq⟩
          rw [Function.update_of_ne (by omega), Function.update_self, e₅,
            Function.update_of_ne (by omega), hq]
      · intro x hx
        rw [Function.update_of_ne (by simp only [SS] at hx; omega), kf x hx]
        exact jk x hx
  · exact ⟨fun u hu => absurd hu (Nat.not_lt_zero _), fun x hx => by
      rw [Function.update_of_ne (by simp only [SS] at hx; omega)]⟩
  · rintro mf ⟨⟨jP, jk⟩, _⟩
    exact ⟨fun u => jP u u.isLt, jk⟩

private theorem spec_writeOut {m n m' k : ℕ} {inp mem : ℕ → ℝ} (hb : Base2 m n m' inp mem)
    (rep : Fin k → Fin n) (ptr : Fin k → ℕ)
    (hrep : ∀ c : Fin k, mem (66 + m * n + 1 + m' * n + m' + n + n + n + c.val) = (rep c : ℝ) + 1)
    (hptr : ∀ c : Fin k, mem (66 + m * n + 1 + m' * n + m' + n + n + n + n + n + c.val) = ptr c)
    (h13 : mem 13 = k) (h27 : mem 27 = (k : ℝ) - 1) (hk : k ≤ n) :
    Spec writeOut mem (k * 13 + 8) (fun mf =>
      mf 2 = ((66 + m * n + 1 + m' * n + m' + n + n + n + n + n + n + (k + k + 1) : ℕ) : ℝ) ∧
      mf 19 = ((k + k + 1 : ℕ) : ℝ) - 1 ∧ mf 0 = 0 ∧ mf 1 = 1 ∧
      mf (66 + m * n + 1 + m' * n + m' + n + n + n + n + n + n + (k + k + 1)) = k ∧
      ∀ i : Fin k,
        mf (66 + m * n + 1 + m' * n + m' + n + n + n + n + n + n + (k + k + 1) + 1 + i.val) =
          (rep i).val ∧
        mf (66 + m * n + 1 + m' * n + m' + n + n + n + n + n + n + (k + k + 1) + 1 + k + i.val) =
          ptr i) := by
  have h0 := hb.1; have h1 := hb.2.1; have h4 := hb.2.2.2.1
  have h17 := hb.2.2.2.2.2.2.2.2.2.2.2.1
  have h37 := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set Rb := 66 + m * n + 1 + m' * n + m' + n + n + n with hRb
  set Pb := Rb + n + n with hPb
  set H := Pb + n + (k + k + 1) with hH
  refine Spec.mono ?_ (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (k * (10 + 3) + 2)))))) ≤
    k * 13 + 8) (fun _ h => h)
  refine Spec.seq (Spec.add' 30 13 13 _) fun m₁ e₁ => ?_
  refine Spec.seq (Spec.add' 30 30 1 _) fun m₂ e₂ => ?_
  refine Spec.seq (Spec.sub' 19 30 1 _) fun m₃ e₃ => ?_
  refine Spec.seq (Spec.add' 2 37 4 _) fun m₄ e₄ => ?_
  refine Spec.seq (Spec.add' 2 2 30 _) fun m₅ e₅ => ?_
  have k₅ : ∀ x, x ≠ 2 → x ≠ 19 → x ≠ 30 → m₅ x = mem x := fun x h1' h2' h3' => by
    rw [e₅, Function.update_of_ne h1', e₄, Function.update_of_ne h1', e₃,
      Function.update_of_ne h2', e₂, Function.update_of_ne h3', e₁, Function.update_of_ne h3']
  have v30 : m₂ 30 = ((k + k + 1 : ℕ) : ℝ) := by
    rw [e₂, Function.update_self, e₁, Function.update_self, Function.update_of_ne (by omega),
      h13, h1]; push_cast; ring
  have v2 : m₅ 2 = (H : ℝ) := by
    simp only [e₅, e₄, e₃, e₂, e₁]; upd
    rw [h37, h4, h13, h1]; simp only [hH, hPb, hRb]; push_cast; ring
  have v19 : m₅ 19 = ((k + k + 1 : ℕ) : ℝ) - 1 := by
    simp only [e₅, e₄, e₃, e₂, e₁]; upd
    rw [h13, h1]; push_cast; ring
  refine Spec.seq (Spec.write' (n := H) v2) fun m₆ e₆ => ?_
  have k₆ : ∀ x, x ≠ 2 → x ≠ 19 → x ≠ 30 → x ≠ H → m₆ x = mem x := fun x h1' h2' h3' h4' => by
    rw [e₆, Function.update_of_ne h4', k₅ x h1' h2' h3']
  let I : ℕ → (ℕ → ℝ) → Prop := fun t mm =>
    (∀ i : Fin k, i.val < t → mm (H + 1 + i.val) = (rep i).val ∧
      mm (H + 1 + k + i.val) = ptr i) ∧
    mm 2 = H ∧ mm 19 = ((k + k + 1 : ℕ) : ℝ) - 1 ∧ mm H = k ∧ mm 13 = k ∧
    ∀ x, x < H → x ≠ 16 → x ≠ 23 → x ≠ 24 → x ≠ 25 → mm x = m₆ x
  refine (Spec.forLoop (i := 16) (lim := 27) (one := 1) k 10 I (by norm_num) (by norm_num) ?_
    (by rw [k₆ 27 (by omega) (by omega) (by omega) (by omega)]; exact h27)
    (by rw [k₆ 1 (by omega) (by omega) (by omega) (by omega)]; exact h1) ?_).mono le_rfl ?_
  · intro t ht mm ⟨iw, i2, i19, iH, i13, ik⟩ hmt hml hmo
    let it : Fin k := ⟨t, ht⟩
    have g : ∀ x, x < H → x ≠ 2 → x ≠ 16 → x ≠ 19 → x ≠ 23 → x ≠ 24 → x ≠ 25 → x ≠ 30 →
        mm x = mem x := fun x hx h1' h2' h3' h4' h5' h6' h7' => by
      rw [ik x hx h2' h4' h5' h6', k₆ x h1' h3' h7' (by omega)]
    refine Spec.mono ?_ (by norm_num : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))) ≤
      10) (fun _ h => h)
    refine Spec.seq (Spec.add' 23 17 16 _) fun n₁ f₁ => ?_
    have a₁ : n₁ 23 = ((Rb + t : ℕ) : ℝ) := by
      rw [f₁, Function.update_self, g 17 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega), h17, hmt]
      simp only [hRb]; push_cast; ring
    refine Spec.seq (Spec.read' a₁) fun n₂ f₂ => ?_
    refine Spec.seq (Spec.sub' 24 24 1 _) fun n₃ f₃ => ?_
    refine Spec.seq (Spec.add' 25 2 16 _) fun n₄ f₄ => ?_
    refine Spec.seq (Spec.add' 25 25 1 _) fun n₅ f₅ => ?_
    have kk : ∀ x, x ≠ 23 → x ≠ 24 → x ≠ 25 → n₅ x = mm x := fun x h1' h2' h3' => by
      rw [f₅, Function.update_of_ne h3', f₄, Function.update_of_ne h3', f₃,
        Function.update_of_ne h2', f₂, Function.update_of_ne h2', f₁, Function.update_of_ne h1']
    have a₅ : n₅ 25 = ((H + 1 + t : ℕ) : ℝ) := by
      simp only [f₅, f₄, f₃, f₂, f₁]; upd
      rw [i2, hmt, hmo]; push_cast; ring
    have a₅' : n₅ 24 = (rep it).val := by
      simp only [f₅, f₄, f₃, f₂, f₁]; upd
      rw [g _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega), hrep it, hmo]
      ring
    refine Spec.seq (Spec.write' a₅) fun n₆ f₆ => ?_
    refine Spec.seq (Spec.add' 23 37 16 _) fun n₇ f₇ => ?_
    have a₇ : n₇ 23 = ((Pb + t : ℕ) : ℝ) := by
      rw [f₇, Function.update_self, f₆]; upd
      rw [kk 37 (by omega) (by omega) (by omega), kk 16 (by omega) (by omega) (by omega),
        g 37 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega), h37, hmt]
      simp only [hPb, hRb]; push_cast; ring
    refine Spec.seq (Spec.read' a₇) fun n₈ f₈ => ?_
    refine Spec.seq (Spec.add' 25 25 13 _) fun n₉ f₉ => ?_
    have a₉ : n₉ 25 = ((H + 1 + k + t : ℕ) : ℝ) := by
      rw [f₉, Function.update_self, f₈, f₇, f₆]; upd
      rw [a₅, kk 13 (by omega) (by omega) (by omega), i13]
      push_cast; ring
    have a₉' : n₉ 24 = ptr it := by
      rw [f₉, f₈, f₇, f₆]; upd
      rw [kk _ (by omega) (by omega) (by omega), g _ (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hptr it
    refine Spec.write' a₉ |>.mono le_rfl fun mf hf => ?_
    subst hf
    have kf : ∀ x, x ≠ 23 → x ≠ 24 → x ≠ 25 → x ≠ H + 1 + t → x ≠ H + 1 + k + t →
        Function.update n₉ (H + 1 + k + t) (n₉ 24) x = mm x := fun x h1' h2' h3' h4' h5' => by
      rw [Function.update_of_ne h5', f₉, Function.update_of_ne h3', f₈, Function.update_of_ne h2',
        f₇, Function.update_of_ne h1', f₆, Function.update_of_ne h4', kk x h1' h2' h3']
    refine ⟨by rw [kf 16 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hmt,
      by rw [kf 27 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hml,
      by rw [kf 1 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hmo,
      fun i hi => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · have kk9 : ∀ x, x ≠ 23 → x ≠ 24 → x ≠ 25 → x ≠ H + 1 + t → n₉ x = mm x :=
          fun x h1' h2' h3' h4' => by
            rw [f₉, Function.update_of_ne h3', f₈, Function.update_of_ne h2', f₇,
              Function.update_of_ne h1', f₆, Function.update_of_ne h4', kk x h1' h2' h3']
        upd
        rw [kk9 _ (by omega) (by omega) (by omega) (by omega),
          kk9 _ (by omega) (by omega) (by omega) (by omega)]
        exact iw i hi
      · have : i = it := Fin.ext hi
        subst this
        rw [show it.val = t from rfl]
        refine ⟨?_, ?_⟩
        · upd
          rw [f₉, f₈, f₇, f₆]; upd
          exact a₅'
        · upd
          exact a₉'
    · rw [Function.update_of_ne (by omega), kf 2 (by omega) (by omega) (by omega) (by omega)
        (by omega)]; exact i2
    · rw [Function.update_of_ne (by omega), kf 19 (by omega) (by omega) (by omega) (by omega)
        (by omega)]; exact i19
    · rw [Function.update_of_ne (by omega), kf H (by omega) (by omega) (by omega) (by omega)
        (by omega)]; exact iH
    · rw [Function.update_of_ne (by omega), kf 13 (by omega) (by omega) (by omega) (by omega)
        (by omega)]; exact i13
    · intro x hx h1' h2' h3' h4'
      rw [Function.update_of_ne h1', kf x h2' h3' h4' (by omega) (by omega)]
      exact ik x hx h1' h2' h3' h4'
  · refine ⟨fun i hi => absurd hi (Nat.not_lt_zero _), ?_, ?_, ?_, ?_, fun x _ hx _ _ _ =>
      Function.update_of_ne hx _ _⟩
    · rw [Function.update_of_ne (by omega), e₆, Function.update_of_ne (by omega)]; exact v2
    · rw [Function.update_of_ne (by omega), e₆, Function.update_of_ne (by omega)]; exact v19
    · rw [Function.update_of_ne (by omega), e₆, Function.update_self,
        k₅ 13 (by omega) (by omega) (by omega)]; exact h13
    · rw [Function.update_of_ne (by omega), k₆ 13 (by omega) (by omega) (by omega)
        (by omega)]; exact h13
  · rintro mf ⟨⟨iw, i2, i19, iH, _, ik⟩, _⟩
    refine ⟨i2, i19, ?_, ?_, iH, fun i => iw i i.isLt⟩
    · rw [ik 0 (by omega) (by omega) (by omega) (by omega) (by omega), k₆ 0 (by omega)
        (by omega) (by omega) (by omega)]; exact h0
    · rw [ik 1 (by omega) (by omega) (by omega) (by omega) (by omega), k₆ 1 (by omega)
        (by omega) (by omega) (by omega)]; exact h1

private theorem classes_card {m n k : ℕ} {M : Matrix (Fin m) (Fin n) Bool} (lab : Fin n → ℕ)
    (rep : Fin k → Fin n) (hiff : ∀ j j', lab j = lab j' ↔ ∀ r, M r j = M r j')
    (hrep : ∀ c, lab (rep c) = c) (hlt : ∀ j, lab j < k) :
    Function.Injective (fun c => M.colSupport (rep c)) ∧
      Finset.univ.image (fun c => M.colSupport (rep c)) = M.colSupports ∧
      M.colSupports.card = k := by
  have hsupp : ∀ j j', M.colSupport j = M.colSupport j' ↔ lab j = lab j' := by
    intro j j'
    rw [hiff]
    constructor
    · intro h r
      have := congrArg (fun s => r ∈ s) h
      simp only [Matrix.mem_colSupport, eq_iff_iff] at this
      exact Bool.eq_iff_iff.2 this
    · intro h; ext r; simp [Matrix.mem_colSupport, h r]
  have hinj : Function.Injective (fun c => M.colSupport (rep c)) := by
    intro a b h
    have := (hsupp _ _).1 h
    rw [hrep, hrep] at this
    exact Fin.ext this
  have himg : Finset.univ.image (fun c => M.colSupport (rep c)) = M.colSupports := by
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Matrix.mem_colSupports]
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨rep c, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨⟨lab j, hlt j⟩, (hsupp _ _).2 ?_⟩
      rw [hrep]
  refine ⟨hinj, himg, ?_⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private theorem spec_general2 {m n m' : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {M' : Matrix (Fin m') (Fin n) Bool} {p : Fin m' → Fin m} {inp mem : ℕ → ℝ}
    (hin : In2 m n m' M M' p inp) (hn : 1 ≤ n) (h0 : mem 0 = 0) (h1 : mem 1 = 1)
    (h3 : mem 3 = m) (h4 : mem 4 = n) (hx : ∀ x, 64 ≤ x → mem x = inp x) :
    Spec general2 mem (16 + ((n * 5 + 3) + ((m * (n * 30 + 10) + 2) +
      ((M.colSupports.card * 5 + n * 11 + 5) + ((M.colSupports.card * (m' * 12 + 9) + 2) +
      ((M.colSupports.card * (M.colSupports.card * (m' * 25 + 25) + 12) + 2) +
      ((M.colSupports.card * 13 + 8) +
        ((M.colSupports.card + M.colSupports.card + 1) * 6 + 196))))))))
      (fun out => ∃ (rep : Fin M.colSupports.card → Fin n)
        (ptr : Fin M.colSupports.card → ℕ),
        Function.Injective (fun c => M.colSupport (rep c)) ∧
        Finset.univ.image (fun c => M.colSupport (rep c)) = M.colSupports ∧
        (∀ u, PtrOK (fun c => M'.colSupport (rep c)) u (ptr u)) ∧
        out 0 = M.colSupports.card ∧
        ∀ i : Fin M.colSupports.card, out (1 + i.val) = (rep i).val ∧
          out (1 + M.colSupports.card + i.val) = ptr i) := by
  set K := M.colSupports.card with hK
  refine Spec.mono (C := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1
      + (1 + ((n * 5 +
      3) + ((m * (n * 30 + 10) + 2) + ((K * 5 + n * 11 + 5) + ((K * (m' * 12 + 9) + 2) + ((K *
      (K * (m' * 25 + 25) + 12) + 2) + ((K * 13 + 8) + (((K + K + 1) * 6 +
      196)))))))))))))))))))))))) ?_ (le_of_eq (by ring)) (fun _ h => h)
  refine Spec.seq (Spec.mul' 9 3 4 _) fun m₁ e₁ => ?_
  refine Spec.seq (Spec.lit' 23 66 _) fun m₂ e₂ => ?_
  refine Spec.seq (Spec.add' 9 9 23 _) fun m₃ e₃ => ?_
  have a₃ : m₃ 9 = ((66 + m * n : ℕ) : ℝ) := by
    simp only [e₃, e₂, e₁]; upd; rw [h3, h4]; push_cast; ring
  refine Spec.seq (Spec.read' a₃) fun m₄ e₄ => ?_
  have a₄ : m₄ 10 = m' := by
    rw [e₄, Function.update_self, e₃, e₂, e₁]; upd; rw [hx _ (by omega)]; exact hin.hmp
  refine Spec.seq (Spec.sub' 6 3 1 _) fun m₅ e₅ => ?_
  refine Spec.seq (Spec.sub' 7 4 1 _) fun m₆ e₆ => ?_
  refine Spec.seq (Spec.sub' 8 10 1 _) fun m₇ e₇ => ?_
  refine Spec.seq (Spec.mul' 11 10 4 _) fun m₈ e₈ => ?_
  refine Spec.seq (Spec.add' 11 11 9 _) fun m₉ e₉ => ?_
  refine Spec.seq (Spec.add' 11 11 10 _) fun m₁₀ e₁₀ => ?_
  refine Spec.seq (Spec.add' 11 11 1 _) fun m₁₁ e₁₁ => ?_
  refine Spec.seq (Spec.add' 12 11 4 _) fun m₁₂ e₁₂ => ?_
  refine Spec.seq (Spec.add' 17 12 4 _) fun m₁₃ e₁₃ => ?_
  refine Spec.seq (Spec.add' 17 17 4 _) fun m₁₄ e₁₄ => ?_
  refine Spec.seq (Spec.add' 18 17 4 _) fun m₁₅ e₁₅ => ?_
  refine Spec.seq (Spec.add' 37 18 4 _) fun m₁₆ e₁₆ => ?_
  have k₄ : ∀ x, x ≠ 9 → x ≠ 10 → x ≠ 23 → m₄ x = mem x := fun x h1' h2' h3' => by
    rw [e₄, e₃, e₂, e₁]; upd
  have r9 : m₄ 9 = ((66 + m * n : ℕ) : ℝ) := by rw [e₄]; upd; exact a₃
  have g0 := k₄ 0 (by omega) (by omega) (by omega)
  have g1 := k₄ 1 (by omega) (by omega) (by omega)
  have g3 := k₄ 3 (by omega) (by omega) (by omega)
  have g4 := k₄ 4 (by omega) (by omega) (by omega)
  have hb : Base2 m n m' inp m₁₆ := by
    subst e₁₆ e₁₅ e₁₄ e₁₃ e₁₂ e₁₁ e₁₀ e₉ e₈ e₇ e₆ e₅
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Function.update_apply]; norm_num; exact g0.trans h0
    · simp only [Function.update_apply]; norm_num; exact g1.trans h1
    · simp only [Function.update_apply]; norm_num; exact g3.trans h3
    · simp only [Function.update_apply]; norm_num; exact g4.trans h4
    · simp only [Function.update_apply]; norm_num; rw [g3, g1, h3, h1]
    · simp only [Function.update_apply]; norm_num; rw [g4, g1, h4, h1]
    · simp only [Function.update_apply]; norm_num; rw [a₄, g1, h1]
    · simp only [Function.update_apply]; norm_num; rw [r9]; push_cast; ring
    · simp only [Function.update_apply]; norm_num; exact a₄
    · simp only [Function.update_apply]; norm_num; rw [a₄, g4, r9, g1, h4, h1]; push_cast; ring
    · simp only [Function.update_apply]; norm_num; rw [a₄, g4, r9, g1, h4, h1]; push_cast; ring
    · simp only [Function.update_apply]; norm_num; rw [a₄, g4, r9, g1, h4, h1]; push_cast; ring
    · simp only [Function.update_apply]; norm_num; rw [a₄, g4, r9, g1, h4, h1]; push_cast; ring
    · simp only [Function.update_apply]; norm_num; rw [a₄, g4, r9, g1, h4, h1]; push_cast; ring
    · intro x hx1 hx2
      simp only [Function.update_apply, show ¬ x = 37 by omega, show ¬ x = 18 by omega,
        show ¬ x = 17 by omega, show ¬ x = 12 by omega, show ¬ x = 11 by omega,
        show ¬ x = 8 by omega, show ¬ x = 7 by omega, show ¬ x = 6 by omega, ↓reduceIte]
      rw [k₄ x (by omega) (by omega) (by omega), hx x hx1]
  have hBR : ∀ (S : ℕ → Prop) (mm : ℕ → ℝ), (∀ x, S x → 13 ≤ x ∧ x ≠ 17 ∧ x ≠ 18 ∧ x ≠ 37 ∧
      (x < 64 ∨ 66 + m * n + 1 + m' * n + m' ≤ x)) → Keeps S m₁₆ mm → Base2 m n m' inp mm :=
    fun S mm hS hk => hb.of_eq fun x hx => hk x fun h => by
      have := hS x h; unfold BaseReg2 at hx; omega
  refine Spec.seq (spec_initLabels hb) fun m₁₇ ⟨hL0, h13, hk17⟩ => ?_
  have hb17 := hBR _ m₁₇ (fun x hx => by omega) hk17
  refine Spec.seq (spec_rows hin hb17 hn hL0 h13)
    fun m₁₈ ⟨lab, k, r13, rL, rlt, riff, rsurj, r1, rn, rk⟩ => ?_
  have hb18 : Base2 m n m' inp m₁₈ := hb17.of_eq fun x hx => rk x (by
    unfold BaseReg2 at hx; omega)
  have hsurj' : ∀ c : Fin k, ∃ j, lab j = c.val := fun c => rsurj c c.isLt
  choose rep' hrep' using hsurj'
  obtain ⟨-, -, hKk⟩ := classes_card lab rep' riff hrep' rlt
  rw [← hK] at hKk
  subst hKk
  refine Spec.seq (spec_findReps hb18 lab rlt rsurj rn rL r13)
    fun m₁₉ ⟨f27, ⟨rep, hrep, hrepv⟩, fk⟩ => ?_
  obtain ⟨hinj, himg, -⟩ := classes_card lab rep riff hrep rlt
  have hb19 : Base2 m n m' inp m₁₉ := hb18.of_eq fun x hx => fk x (by
    unfold BaseReg2 at hx; omega)
  have f13 : m₁₉ 13 = K := by rw [fk 13 (by omega)]; exact r13
  refine Spec.seq (spec_cards hin hb19 rep rn hrepv f27) fun m₂₀ ⟨hcard, ck⟩ => ?_
  have hb20 : Base2 m n m' inp m₂₀ := hb19.of_eq fun x hx => ck x (by
    unfold BaseReg2 at hx; omega)
  have c27 : m₂₀ 27 = (K : ℝ) - 1 := by rw [ck 27 (by omega)]; exact f27
  have crep : ∀ c : Fin K, m₂₀ (66 + m * n + 1 + m' * n + m' + n + n + n + c.val) =
      (rep c : ℝ) + 1 := fun c => by rw [ck _ (by omega)]; exact hrepv c
  have c13 : m₂₀ 13 = K := by rw [ck 13 (by omega)]; exact f13
  refine Spec.seq (spec_parents hin hb20 rep rn crep hcard c27) fun m₂₁ ⟨hptr, pk⟩ => ?_
  choose ptr hptrv hptrok using hptr
  have hb21 : Base2 m n m' inp m₂₁ := hb20.of_eq fun x hx => pk x (by
    unfold BaseReg2 at hx; omega)
  have p27 : m₂₁ 27 = (K : ℝ) - 1 := by rw [pk 27 (by omega)]; exact c27
  have p13 : m₂₁ 13 = K := by rw [pk 13 (by omega)]; exact c13
  have prep : ∀ c : Fin K, m₂₁ (66 + m * n + 1 + m' * n + m' + n + n + n + c.val) =
      (rep c : ℝ) + 1 := fun c => by rw [pk _ (by omega)]; exact crep c
  refine Spec.seq (spec_writeOut hb21 rep ptr prep hptrv p13 p27 rn)
    fun m₂₂ ⟨w2, w19, w0, w1, wH, wbuf⟩ => ?_
  refine (spec_phaseCopy (H := 66 + m * n + 1 + m' * n + m' + n + n + n + n + n + n +
    (K + K + 1)) (L := K + K + 1) (by omega) (by omega) (by omega) w0 w1 w2 w19).mono le_rfl ?_
  intro out hout
  refine ⟨rep, ptr, hinj, himg, hptrok, ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [hout 0 (by omega), Nat.add_zero]; exact wH
  · rw [hout _ (by omega), ← (wbuf i).1]; congr 1; ring
  · rw [hout _ (by omega), ← (wbuf i).2]; congr 1; ring

private theorem spec_prog2 {m n m' : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {M' : Matrix (Fin m') (Fin n) Bool} {p : Fin m' → Fin m} {inp : ℕ → ℝ}
    (hin : In2 m n m' M M' p inp) :
    Spec prog2 inp (6 + if 1 ≤ m ∧ 1 ≤ n then (16 + ((n * 5 + 3) + ((m * (n * 30 + 10) + 2) +
      ((M.colSupports.card * 5 + n * 11 + 5) + ((M.colSupports.card * (m' * 12 + 9) + 2) +
      ((M.colSupports.card * (M.colSupports.card * (m' * 25 + 25) + 12) + 2) +
      ((M.colSupports.card * 13 + 8) +
        ((M.colSupports.card + M.colSupports.card + 1) * 6 + 196)))))))) + 4 else 6)
      (fun out =>
        (1 ≤ m → 1 ≤ n → ∃ (rep : Fin M.colSupports.card → Fin n)
          (ptr : Fin M.colSupports.card → ℕ),
          Function.Injective (fun c => M.colSupport (rep c)) ∧
          Finset.univ.image (fun c => M.colSupport (rep c)) = M.colSupports ∧
          (∀ u, PtrOK (fun c => M'.colSupport (rep c)) u (ptr u)) ∧
          out 0 = M.colSupports.card ∧
          ∀ i : Fin M.colSupports.card, out (1 + i.val) = (rep i).val ∧
            out (1 + M.colSupports.card + i.val) = ptr i) ∧
        (m = 0 → 1 ≤ n → out 0 = 1 ∧ out 1 = 0 ∧ out 2 = 0) ∧ (n = 0 → out 0 = 0)) := by
  refine Spec.mono ?_ (le_of_eq (by ring) : 1 + (1 + (1 + (1 + (1 + (1 +
    (if 1 ≤ m ∧ 1 ≤ n then (16 + ((n * 5 + 3) + ((m * (n * 30 + 10) + 2) +
      ((M.colSupports.card * 5 + n * 11 + 5) + ((M.colSupports.card * (m' * 12 + 9) + 2) +
      ((M.colSupports.card * (M.colSupports.card * (m' * 25 + 25) + 12) + 2) +
      ((M.colSupports.card * 13 + 8) +
        ((M.colSupports.card + M.colSupports.card + 1) * 6 + 196)))))))) + 4 else 6)))))) ≤ _)
            (fun _ h => h)
  refine Spec.seq (Spec.lit' 0 0 _) fun m₁ e₁ => ?_
  refine Spec.seq (Spec.lit' 1 1 _) fun m₂ e₂ => ?_
  refine Spec.seq (Spec.lit' 23 64 _) fun m₃ e₃ => ?_
  refine Spec.seq (Spec.read' (n := 64) (by rw [e₃, Function.update_self])) fun m₄ e₄ => ?_
  refine Spec.seq (Spec.lit' 23 65 _) fun m₅ e₅ => ?_
  refine Spec.seq (Spec.read' (n := 65) (by rw [e₅, Function.update_self])) fun m₆ e₆ => ?_
  have k₆ : ∀ x, 64 ≤ x → m₆ x = inp x := by
    intro x hx; rw [e₆, e₅, e₄, e₃, e₂, e₁]; upd
  have h0 : m₆ 0 = 0 := by rw [e₆, e₅, e₄, e₃, e₂, e₁]; upd; norm_num
  have h1 : m₆ 1 = 1 := by rw [e₆, e₅, e₄, e₃, e₂, e₁]; upd; norm_num
  have h3 : m₆ 3 = m := by
    rw [e₆, e₅, Function.update_of_ne (by omega), Function.update_of_ne (by omega), e₄,
      Function.update_self, e₃, e₂, e₁]; upd; exact hin.hm
  have h4 : m₆ 4 = n := by
    rw [e₆, Function.update_self, e₅, e₄, e₃, e₂, e₁]; upd; exact hin.hn
  by_cases hmn : 1 ≤ m ∧ 1 ≤ n
  · have hle : m₆ 1 ≤ m₆ 4 := by rw [h1, h4]; exact_mod_cast hmn.2
    have hle' : m₆ 1 ≤ m₆ 3 := by rw [h1, h3]; exact_mod_cast hmn.1
    refine Spec.mono (Spec.ite_pos hle (Spec.ite_pos hle'
      ((spec_general2 hin hmn.2 h0 h1 h3 h4 k₆).mono le_rfl fun out hout => ?_)))
      (by simp [hmn]) (fun _ h => h)
    exact ⟨fun _ _ => hout, fun h => by omega, fun h => by omega⟩
  · refine Spec.mono (C := 6) ?_ (by simp [hmn]) (fun _ h => h)
    by_cases hn : 1 ≤ n
    · have hm : m = 0 := by omega
      have hle : m₆ 1 ≤ m₆ 4 := by rw [h1, h4]; exact_mod_cast hn
      have hlt : ¬ m₆ 1 ≤ m₆ 3 := by rw [h1, h3, hm]; norm_num
      refine Spec.mono (Spec.ite_pos hle (Spec.ite_neg hlt (C := 1 + (1 + 1)) ?_)) (by norm_num)
        (fun _ h => h)
      refine Spec.seq (Spec.lit' 2 0 _) fun n₁ f₁ => ?_
      refine Spec.seq (Spec.lit' 1 0 _) fun n₂ f₂ => ?_
      refine Spec.lit' 0 1 _ |>.mono le_rfl fun mf hf => ?_
      subst hf f₂ f₁
      refine ⟨fun h => by omega, fun _ _ => ⟨by simp, by simp [],
        by simp []⟩, fun h => by omega⟩
    · have hn0 : n = 0 := by omega
      have hlt : ¬ m₆ 1 ≤ m₆ 4 := by rw [h1, h4, hn0]; norm_num
      refine Spec.mono (Spec.ite_neg hlt (Spec.skip ?_)) (by norm_num) (fun _ h => h)
      exact ⟨fun _ h => by omega, fun _ h => by omega, fun _ => h0⟩

private theorem cost2_le {m n m' k : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hkn : k ≤ n)
    (hk0 : m' = 0 → k ≤ 1) :
    6 + ((16 + ((n * 5 + 3) + ((m * (n * 30 + 10) + 2) + ((k * 5 + n * 11 + 5) +
      ((k * (m' * 12 + 9) + 2) + ((k * (k * (m' * 25 + 25) + 12) + 2) + ((k * 13 + 8) +
        ((k + k + 1) * 6 + 196)))))))) + 4) + 1 ≤ 400 * (1 + (m * n + m' * k ^ 2)) := by
  have hmn : n ≤ m * n := Nat.le_mul_of_pos_left _ hm
  have hm' : m ≤ m * n := Nat.le_mul_of_pos_right _ hn
  have hkk : k * k ≤ 1 + m' * k ^ 2 := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · have := hk0 h; subst h; nlinarith
    · nlinarith
  have hkm : k * m' ≤ 1 + m' * k ^ 2 := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · nlinarith
  have e1 : k * (m' * 12 + 9) = 12 * (k * m') + 9 * k := by ring
  have e2 : k * (k * (m' * 25 + 25) + 12) = 25 * (m' * k ^ 2) + 25 * (k * k) + 12 * k := by ring
  have e3 : m * (n * 30 + 10) = 30 * (m * n) + 10 * m := by ring
  rw [e1, e2, e3]
  nlinarith

/-- **From a conflict-free row split to a branching.** One arithmetic program does the following
for every binary `m × n` matrix `M` with `k` distinct column supports and every conflict-free row
split `M'` of `M` with `m'` rows along a map `p`, given the input encoding of `EncodesOriginal` and
`M'` and `p` encoded from cell `66 + m n` as in `EncodesSplit`. It halts within
`400 (1 + m n + m' k²)` executed instructions, the final `halt` included, with a digraph `B` on the
column supports of `M` encoded from cell `0` as in `EncodesBranching`, where `B` is a branching of
the containment digraph of `M`, its number `|U(B)|` of uncovered pairs is at most `m'` and its
number `|I(B)|` of irreducible vertices is at most the number of distinct rows of `M'`.

Source: Hujdurović, Husić, Milanič, Rizzi and Tomescu, "Perfect phylogenies via branchings in
acyclic digraphs and a generalization of Dilworth's theorem", ACM Transactions on Algorithms 14
(2018), https://doi.org/10.1145/3182178; arXiv:1701.05492, Theorem 2.1 and Lemma 2.3. The
program, its machine model and its bound, which has no matrix multiplication term, are derived
here. -/
theorem exists_splitBranching_program :
    ∃ code : List Instruction, ArithmeticProgram code ∧
      ∀ (m n k : ℕ) (M : Matrix (Fin m) (Fin n) Bool), M.colSupports.card = k →
        ∀ (m' : ℕ) (M' : Matrix (Fin m') (Fin n) Bool) (p : Fin m' → Fin m),
        M'.IsRowSplit M p → M'.IsConflictFree →
        ∀ input : ℕ → ℝ, EncodesOriginal input M → EncodesSplit (66 + m * n) input m' M' p →
        RunsWithin code input (400 * (1 + (m * n + m' * k ^ 2 : ℕ))) fun output =>
          ∃ B : Digraph M.colSupports,
            EncodesBranching 0 output M B ∧ M.containmentDigraph.IsBranching B ∧
            (M.uncoveredPairs B).card ≤ m' ∧
            (M.irreducibleVertices B).card ≤ M'.numDistinctRows := by
  refine ⟨prog2.toCode, fun a b => Prog.exp_not_mem_toCode (by decide) a b, ?_⟩
  intro m n k M hk m' M' p hS hcf input ⟨hi64, hi65, hiM⟩ ⟨his, hiM', hip⟩
  have hin : In2 m n m' M M' p input :=
    ⟨hi64, hi65, fun i j => hiM i j, his, fun r j => by
      have := hiM' r j; rw [show 66 + m * n + 1 + r.val * n + j.val =
        66 + m * n + 1 + r.val * n + j.val from rfl]; exact this, hip⟩
  obtain ⟨out, c, hex, hc, hpost⟩ := spec_prog2 hin
  refine ⟨c + 1, out, Prog.Exec.run_toCode hex, ?_, ?_⟩
  · -- the cost
    have hkn : k ≤ n := by
      rw [← hk, Matrix.colSupports]; exact (Finset.card_image_le).trans (by simp)
    have hk0 : m' = 0 → k ≤ 1 := by
      intro h0
      subst h0
      have hall : ∀ j : Fin n, M.colSupport j = ∅ := by
        intro j
        ext r
        simp only [Matrix.mem_colSupport, Finset.notMem_empty, iff_false, Bool.not_eq_true]
        rw [Bool.eq_false_iff]
        intro h
        obtain ⟨i', _, _⟩ := (hS r j).1 h
        exact i'.elim0
      rw [← hk]
      calc M.colSupports.card ≤ ({∅} : Finset (Finset (Fin m))).card := by
            apply Finset.card_le_card
            intro s hs
            obtain ⟨j, rfl⟩ := Matrix.mem_colSupports.1 hs
            simp [hall j]
        _ = 1 := by simp
    by_cases hmn : 1 ≤ m ∧ 1 ≤ n
    · simp only [hmn, and_self, ↓reduceIte] at hc
      rw [hk] at hc
      have := cost2_le hmn.1 hmn.2 hkn hk0
      have hc' : ((c + 1 : ℕ) : ℝ) ≤ ((400 * (1 + (m * n + m' * k ^ 2)) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : c + 1 ≤ 400 * (1 + (m * n + m' * k ^ 2)))
      push_cast at hc' ⊢
      linarith
    · simp only [hmn, ↓reduceIte] at hc
      have : (c : ℝ) + 1 ≤ 13 := by exact_mod_cast (by omega : c + 1 ≤ 13)
      have hX : (0 : ℝ) ≤ ((m * n + m' * k ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast at hX ⊢
      linarith
  · -- the branching
    by_cases hmn : 1 ≤ m ∧ 1 ≤ n
    · obtain ⟨rep, ptr, hinj, himg, hptrok, o0, ocells⟩ := hpost.1 hmn.1 hmn.2
      let vtx : Fin M.colSupports.card → M.colSupports := fun c =>
        ⟨M.colSupport (rep c), M.colSupport_mem_colSupports _⟩
      have vsurj : ∀ X : M.colSupports, ∃ c, vtx c = X := by
        intro X
        have hx : (X : Finset (Fin m)) ∈ Finset.univ.image (fun c => M.colSupport (rep c)) := by
          rw [himg]; exact X.2
        rw [Finset.mem_image] at hx
        obtain ⟨c, _, hc⟩ := hx
        exact ⟨c, Subtype.ext hc⟩
      choose idx hidx using vsurj
      have idx_vtx : ∀ c, idx (vtx c) = c := fun c => hinj (congrArg Subtype.val (hidx (vtx c)))
      let S : Fin M.colSupports.card → Finset (Fin m') := fun c => M'.colSupport (rep c)
      have hsupp : ∀ c (r : Fin m), r ∈ M.colSupport (rep c) ↔ ∃ r' ∈ S c, p r' = r := by
        intro c r
        rw [Matrix.mem_colSupport, hS r (rep c)]
        simp only [S, Matrix.mem_colSupport]
        exact ⟨fun ⟨i', h1, h2⟩ => ⟨i', h2, h1⟩, fun ⟨i', h1, h2⟩ => ⟨i', h2, h1⟩⟩
      have Sinj : ∀ a b, S a = S b → a = b := by
        intro a b h
        apply hinj
        ext r
        simp only [hsupp, h]
      have lam : ∀ a b, S a ⊆ S b ∨ S b ⊆ S a ∨ Disjoint (S a) (S b) := fun a b =>
        Matrix.isConflictFree_iff_laminar.1 hcf (rep a) (rep b)
      have hptrK : ∀ u, ptr u ≤ M.colSupports.card := by
        intro u
        rcases hptrok u with ⟨h, _⟩ | ⟨v, h, _⟩
        · omega
        · have := v.isLt; omega
      let B : Digraph M.colSupports := { Adj := fun X Y => ptr (idx X) = (idx Y).val + 1 }
      have hBadj : ∀ X Y, B.Adj X Y ↔ ((M'.colSupport (rep (idx X))).Nonempty ∧
          M'.colSupport (rep (idx X)) ⊂ M'.colSupport (rep (idx Y)) ∧
          ∀ w, ¬ (M'.colSupport (rep (idx X)) ⊂ M'.colSupport (rep (idx w)) ∧
            M'.colSupport (rep (idx w)) ⊂ M'.colSupport (rep (idx Y)))) := by
        intro X Y
        change ptr (idx X) = (idx Y).val + 1 ↔ _
        constructor
        · intro h
          rcases hptrok (idx X) with ⟨h0, _⟩ | ⟨v0, hv0, hne, hss, hmin⟩
          · omega
          · have hv : v0 = idx Y := Fin.ext (by omega)
            subst hv
            exact ⟨hne, hss, fun w ⟨h1, h2⟩ =>
              absurd (hmin (idx w) h1) (not_le.2 (Finset.card_lt_card h2))⟩
        · rintro ⟨hne, hss, hbetween⟩
          rcases hptrok (idx X) with ⟨_, hcase⟩ | ⟨v0, hv0, _, hss0, hmin⟩
          · rcases hcase with h | h
            · exact absurd h hne.ne_empty
            · exact absurd hss (h _)
          · suffices hv : v0 = idx Y by rw [hv0, hv]
            rcases lam v0 (idx Y) with h | h | h
            · by_cases he : S v0 = S (idx Y)
              · exact Sinj _ _ he
              · exfalso
                apply hbetween (vtx v0)
                rw [idx_vtx]
                exact ⟨hss0, Finset.ssubset_iff_subset_ne.2 ⟨h, he⟩⟩
            · by_cases he : S (idx Y) = S v0
              · exact (Sinj _ _ he).symm
              · exact absurd (hmin (idx Y) hss)
                  (not_le.2 (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨h, he⟩)))
            · exfalso
              obtain ⟨r, hr⟩ := hne
              exact Finset.disjoint_left.1 h (hss0.subset hr) (hss.subset hr)
      obtain ⟨hBr, hU, hI⟩ := M.isBranching_of_isRowSplit_of_cols hS hcf (fun X => rep (idx X))
        (fun X => congrArg Subtype.val (hidx X)) B hBadj
      refine ⟨B, ⟨M.colSupports.card, rep, rfl, hinj, himg, by rw [o0], fun i => ?_,
        fun i => ⟨ptr i, hptrK i, ?_⟩,
        fun i j => ?_⟩, hBr, by simpa using hU, hI⟩
      · rw [show 0 + 1 + i.val = 1 + i.val by ring]; exact (ocells i).1
      · rw [show 0 + 1 + M.colSupports.card + i.val = 1 + M.colSupports.card + i.val by ring]
        exact (ocells i).2
      · rw [show 0 + 1 + M.colSupports.card + i.val = 1 + M.colSupports.card + i.val by ring,
          (ocells i).2]
        change ptr (idx (vtx i)) = (idx (vtx j)).val + 1 ↔ _
        rw [idx_vtx, idx_vtx, Nat.cast_inj]
    · -- empty matrices
      have hpost2 := hpost.2
      refine ⟨⊥, ?_, Digraph.isBranching_bot _, ?_, ?_⟩
      · by_cases hn : 1 ≤ n
        · have hm : m = 0 := by omega
          subst hm
          obtain ⟨o0, o1, o2⟩ := hpost2.1 rfl hn
          have hall : ∀ j : Fin n, M.colSupport j = ∅ := fun j => by
            ext r; exact r.elim0
          have hcs : M.colSupports = {∅} := by
            ext s
            simp only [Matrix.mem_colSupports, Finset.mem_singleton]
            constructor
            · rintro ⟨j, rfl⟩; exact hall j
            · rintro rfl; exact ⟨⟨0, hn⟩, hall _⟩
          refine ⟨1, fun _ => ⟨0, hn⟩, by rw [hcs]; simp, fun a b _ => Subsingleton.elim a b,
            ?_, by rw [o0]; norm_num, fun i => ?_, fun i => ⟨0, by omega, ?_⟩, fun i j => ?_⟩
          · rw [hcs]; ext s; simp [hall]
          · have : i = 0 := Subsingleton.elim _ _
            subst this; simpa using o1
          · have : i = 0 := Subsingleton.elim _ _
            subst this; simpa using o2
          · have : i = 0 := Subsingleton.elim _ _
            have : j = 0 := Subsingleton.elim _ _
            subst_vars
            simp only [Digraph.bot_adj, false_iff]
            simp [o2]
        · have hn0 : n = 0 := by omega
          subst hn0
          have o0 := hpost2.2 rfl
          have hcs : M.colSupports = ∅ := by simp [Matrix.colSupports]
          refine ⟨0, fun i => i.elim0, by rw [hcs]; simp, fun a _ _ => a.elim0, ?_,
            by rw [o0]; norm_num, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
          rw [hcs]; simp
      · have : (M.uncoveredPairs ⊥).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro x hx
          have hr := ((Matrix.mem_uncoveredPairs M).1 hx).1
          obtain ⟨j, hj⟩ := Matrix.mem_colSupports.1 x.2.2
          have : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact x.1.elim0
          exact hmn ⟨this, Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact j.elim0⟩
        omega
      · have : (M.irreducibleVertices ⊥).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro v hv
          obtain ⟨r, hr, _⟩ := (Matrix.mem_irreducibleVertices M).1 hv
          obtain ⟨j, hj⟩ := Matrix.mem_colSupports.1 v.2
          have : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact r.elim0
          exact hmn ⟨this, Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact j.elim0⟩
        omega

set_option linter.unusedVariables false in
/-- **Running times of the conflict-free row split and uncovering branching correspondence.**
Let `ω` be a binary matrix multiplication exponent. For binary `m × n` matrices `M` with `k`
distinct column supports, one arithmetic program turns every branching `B` of the containment
digraph of `M` into a conflict-free row split of `M` with exactly `|U(B)|` rows and `|I(B)|`
distinct rows in `O(kmn)` executed instructions; and one arithmetic program turns every
conflict-free row split of `M` with `m'` rows into a branching `B` whose numbers of uncovered
pairs and of irreducible vertices are at most its numbers of rows and of distinct rows, in
`O(mn + m'k² + k^ω)` executed instructions. The constants are uniform in all dimensions and
inputs, and the additive `1` accommodates empty instances. Branching vertices are encoded by
representative columns, in any order. Consequently `γ(M) = β(M)` and `η(M) = ζ(M)`. This last
clause, and both constructions without their running times, are proved as
`Matrix.conflictFreeRowSplit_branching_correspondence`.

Source: Hujdurović, Husić, Milanič, Rizzi and Tomescu, "Perfect phylogenies via branchings in
acyclic digraphs and a generalization of Dilworth's theorem", ACM Transactions on Algorithms 14
(2018), https://doi.org/10.1145/3182178; arXiv:1701.05492, Sections 1–2, Theorem 2.1 and
Definition 2.2. -/
theorem conflictFreeRowSplits_eq_minimumUncoveringBranchings
    (ω : ℝ) (hω : BinaryMatrixMultiplicationExponent ω) :
    (∃ (code : List Instruction) (C : ℝ), ArithmeticProgram code ∧ 0 < C ∧
      ∀ (m n k : ℕ) (M : Matrix (Fin m) (Fin n) Bool)
        (hk : M.colSupports.card = k) (B : Digraph M.colSupports)
        (hB : M.containmentDigraph.IsBranching B) (input : ℕ → ℝ),
        EncodesOriginal input M → EncodesBranching (66 + m * n) input M B →
        RunsWithin code input (C * (1 + (k * m * n : ℕ))) fun output =>
          ∃ (m' : ℕ) (M' : Matrix (Fin m') (Fin n) Bool) (p : Fin m' → Fin m),
            EncodesSplit 0 output m' M' p ∧ M'.IsRowSplit M p ∧ M'.IsConflictFree ∧
            m' = (M.uncoveredPairs B).card ∧
            M'.numDistinctRows = (M.irreducibleVertices B).card) ∧
    (∃ (code : List Instruction) (C : ℝ), ArithmeticProgram code ∧ 0 < C ∧
      ∀ (m n k : ℕ) (M : Matrix (Fin m) (Fin n) Bool)
        (hk : M.colSupports.card = k) (m' : ℕ) (M' : Matrix (Fin m') (Fin n) Bool)
        (p : Fin m' → Fin m) (hS : M'.IsRowSplit M p) (hcf : M'.IsConflictFree)
        (input : ℕ → ℝ),
        EncodesOriginal input M → EncodesSplit (66 + m * n) input m' M' p →
        RunsWithin code input (C * (1 + (m * n + m' * k ^ 2 : ℕ) +
          (k : ℝ) ^ ω)) fun output =>
          ∃ B : Digraph M.colSupports,
            EncodesBranching 0 output M B ∧ M.containmentDigraph.IsBranching B ∧
            (M.uncoveredPairs B).card ≤ m' ∧
            (M.irreducibleVertices B).card ≤ M'.numDistinctRows) ∧
    (∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) Bool),
      M.minConflictFreeSplitRows = M.minUncoveredPairs ∧
        M.minConflictFreeSplitDistinctRows = M.minIrreducibleVertices) := by
  refine ⟨?_, ?_, fun _ _ M => M.conflictFreeRowSplit_branching_correspondence.2.2⟩
  · obtain ⟨code, hcode, h⟩ := exists_branchingSplit_program
    exact ⟨code, 1100, hcode, by norm_num, fun m n k M hk B hB input hI hE =>
      h m n k M hk B hB input hI hE⟩
  · obtain ⟨code, hcode, h⟩ := exists_splitBranching_program
    refine ⟨code, 400, hcode, by norm_num, fun m n k M hk m' M' p hS hcf input hI hE => ?_⟩
    obtain ⟨t, out, hrun, ht, hpost⟩ := h m n k M hk m' M' p hS hcf input hI hE
    have hpow : (0 : ℝ) ≤ (k : ℝ) ^ ω := Real.rpow_nonneg (Nat.cast_nonneg _) ω
    exact ⟨t, out, hrun, by linarith, hpost⟩

end WantedExt.Biology.ConflictFreeRowSplitsWanted
