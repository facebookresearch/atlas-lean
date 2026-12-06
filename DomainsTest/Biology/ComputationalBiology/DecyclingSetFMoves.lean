/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.DecyclingSetFMoves
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

/-!
# Tests for F-moves between minimum decycling sets

Words of lengths 2 and 3 over the binary alphabet, and of length 3 over the DNA alphabet, exercise
the companion sets, the homopolymer case, F-moves, RF-moves and I-moves, the two minimum decycling
sets of binary words of length two (Mykkeltveit's set and its F-move), the window guarantee and the
remaining path length, and the edge cases behind the derived hypotheses (an empty alphabet for
Proposition 1, equal words and a non-minimum set for Lemma 1).
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.DecyclingSetFMoves

open Domains.Biology.ComputationalBiology.DecyclingSetFMoves
open Domains.Biology.ComputationalBiology.MykkeltveitDecyclingSet
open MetaMathlibExt MetaMathlibExt.UniversalHittingSet

variable {σ : ℕ}

/-! ### Arcs and companions -/

/-- `10` is a left companion of the word `0`. -/
example : (![1, 0] : Fin 2 → Fin 2) ∈ leftCompanions ![0] := by
  simp only [leftCompanions, Set.mem_range]
  decide

/-- `01` is not a left companion of `0`: its suffix is `1`. -/
example : (![0, 1] : Fin 2 → Fin 2) ∉ leftCompanions ![0] := by
  simp only [leftCompanions, Set.mem_range]
  decide

/-- The homopolymer `00` is a left companion of `0`. -/
example : (![0, 0] : Fin 2 → Fin 2) ∈ leftCompanions ![0] := by
  simp only [leftCompanions, Set.mem_range]
  decide

/-- `01` is a right companion of `0` and `10` is not. -/
example : (![0, 1] : Fin 2 → Fin 2) ∈ rightCompanions ![0] ∧
    (![1, 0] : Fin 2 → Fin 2) ∉ rightCompanions ![0] := by
  simp only [rightCompanions, Set.mem_range]
  decide

/-- The homopolymer `00` is a right companion of `0`. -/
example : (![0, 0] : Fin 2 → Fin 2) ∈ rightCompanions ![0] := by
  simp only [rightCompanions, Set.mem_range]
  decide

/-- Over the DNA alphabet `ACG = 012` and `TCG = 312` are left companions of `CG = 12` and
`CGT = 123` is a right companion, while `GCC = 211` is no left and `GCA = 210` no right
companion. -/
example : (![0, 1, 2] : Fin 3 → Fin 4) ∈ leftCompanions ![1, 2] ∧
    (![3, 1, 2] : Fin 3 → Fin 4) ∈ leftCompanions ![1, 2] ∧
    (![1, 2, 3] : Fin 3 → Fin 4) ∈ rightCompanions ![1, 2] ∧
    (![2, 1, 1] : Fin 3 → Fin 4) ∉ leftCompanions ![1, 2] ∧
    (![2, 1, 0] : Fin 3 → Fin 4) ∉ rightCompanions ![1, 2] := by
  simp only [leftCompanions, rightCompanions, Set.mem_range]
  decide

/-- The characterizations by suffix and prefix agree on `ACG` and `CGT`. -/
example : (![0, 1, 2] : Fin 3 → Fin 4) ∈ leftCompanions ![1, 2] ∧
    (![1, 2, 3] : Fin 3 → Fin 4) ∈ rightCompanions ![1, 2] := by
  rw [mem_leftCompanions_iff, mem_rightCompanions_iff]
  decide

/-- The homopolymer `00` is both a left and a right companion of `0`. -/
example : (Fin.cons 0 ![0] : Fin 2 → Fin 2) = Fin.snoc ![0] 0 :=
  cons_eq_snoc_iff.2 ⟨by decide, rfl⟩

/-- `10` and `01` differ: only homopolymers are both companions. -/
example : (Fin.cons 1 ![0] : Fin 2 → Fin 2) ≠ Fin.snoc ![0] 1 := fun h =>
  absurd ((cons_eq_snoc_iff.1 h).1 0) (by decide)

/-- `00` and `01` differ: the letters must agree too. -/
example : (Fin.cons 0 ![0] : Fin 2 → Fin 2) ≠ Fin.snoc ![0] 1 := fun h =>
  absurd (cons_eq_snoc_iff.1 h).2 (by decide)

/-- For words of length one every left companion of the empty word is a right companion. -/
example (a : Fin 3) : (Fin.cons a Fin.elim0 : Fin 1 → Fin 3) = Fin.snoc Fin.elim0 a :=
  cons_eq_snoc_iff.2 ⟨fun i => i.elim0, rfl⟩

/-- The two arc predicates agree on `10 → 01`. -/
example : IsDeBruijnArc (![1, 0] : Fin 2 → Fin 2) ![0, 1] :=
  deBruijnAdj_iff_isDeBruijnArc.1 (by unfold DeBruijnAdj; decide)

/-- `011 → 110` is an arc: the suffix `11` is the prefix `11`. -/
example : DeBruijnAdj (![0, 1, 1] : Fin 3 → Fin 2) ![1, 1, 0] :=
  deBruijnAdj_iff_tail_eq_init.2 (by decide)

/-- `011 → 010` is no arc. -/
example : ¬ DeBruijnAdj (![0, 1, 1] : Fin 3 → Fin 2) ![0, 1, 0] := by
  rw [deBruijnAdj_iff_tail_eq_init]
  decide

/-- The out-neighbours of `011` are the right companions of `11`. -/
example : (![1, 1, 0] : Fin 3 → Fin 2) ∈ rightCompanions (Fin.tail ![0, 1, 1]) :=
  deBruijnAdj_iff_mem_rightCompanions.1 (by unfold DeBruijnAdj; decide)

/-- The in-neighbours of `110` are the left companions of `11`. -/
example : (![0, 1, 1] : Fin 3 → Fin 2) ∈ leftCompanions (Fin.init ![1, 1, 0]) :=
  deBruijnAdj_iff_mem_leftCompanions.1 (by unfold DeBruijnAdj; decide)

/-- Every left companion of `01` has an arc to every right companion of `01`. -/
example : DeBruijnAdj (Fin.cons 1 ![0, 1] : Fin 3 → Fin 2) (Fin.snoc ![0, 1] 0) :=
  deBruijnAdj_cons_snoc _ _ _

/-- `01` is a rotation of `10`. -/
example : (![0, 1] : Fin 2 → Fin 2) ∈ tupleRotationOrbit (![1, 0] : Fin 2 → Fin 2) := by
  have h := snoc_mem_tupleRotationOrbit_cons (![0] : Fin 1 → Fin 2) 1
  rwa [show (Fin.snoc ![0] 1 : Fin 2 → Fin 2) = ![0, 1] by decide,
    show (Fin.cons 1 ![0] : Fin 2 → Fin 2) = ![1, 0] by decide] at h

/-! ### F-moves, RF-moves and I-moves -/

/- The F-move at `0` turns `{00, 10, 11}` into `{00, 01, 11}`. -/
theorem fMove_zero : fMove ![0] {x : Fin 2 → Fin 2 | x ≠ ![0, 1]} = {x | x ≠ ![1, 0]} := by
  ext x
  simp only [fMove, Set.mem_union, Set.mem_sdiff, mem_leftCompanions_iff,
    mem_rightCompanions_iff, Set.mem_ofPred_eq]
  revert x
  decide

/- The F-move at `1` turns `{00, 01, 11}` into `{00, 10, 11}`. -/
theorem fMove_one : fMove ![1] {x : Fin 2 → Fin 2 | x ≠ ![1, 0]} = {x | x ≠ ![0, 1]} := by
  ext x
  simp only [fMove, Set.mem_union, Set.mem_sdiff, mem_leftCompanions_iff,
    mem_rightCompanions_iff, Set.mem_ofPred_eq]
  revert x
  decide

/-- The RF-move at `0` turns `{00, 01, 11}` back into `{00, 10, 11}`. -/
example : rfMove ![0] {x : Fin 2 → Fin 2 | x ≠ ![1, 0]} = {x | x ≠ ![0, 1]} := by
  ext x
  simp only [rfMove, Set.mem_union, Set.mem_sdiff, mem_leftCompanions_iff,
    mem_rightCompanions_iff, Set.mem_ofPred_eq]
  revert x
  decide

/-- The F-move at `0` keeps the homopolymer `00`, which is both a left and a right companion. -/
example : (![0, 0] : Fin 2 → Fin 2) ∈ fMove ![0] {x | x ≠ ![0, 1]} := by
  rw [fMove_zero]
  decide

/-- Adding the right companions before removing the left ones drops `00` and leaves its loop. -/
example : ¬ IsDecyclingSet
    (({x : Fin 2 → Fin 2 | x ≠ ![0, 1]} ∪ rightCompanions ![0]) \ leftCompanions ![0]) := by
  intro h
  obtain ⟨j, -, hj⟩ := h 1 (fun _ => ![0, 0])
    ⟨Nat.one_pos, fun _ => (by unfold DeBruijnAdj; decide :
      DeBruijnAdj (![0, 0] : Fin 2 → Fin 2) ![0, 0]), fun _ => rfl⟩
  rw [Set.mem_sdiff, mem_leftCompanions_iff] at hj
  exact hj.2 (by decide)

/- In `{001, 011}` the I-move at `01` is valid: `001` is a left and `011` a right companion. -/
theorem isValidIMove_ex :
    IsValidIMove ![0, 1] {x : Fin 3 → Fin 2 | x = ![0, 0, 1] ∨ x = ![0, 1, 1]} := by
  simp only [IsValidIMove, leftCompanions, rightCompanions, Set.range_subset_iff,
    Set.mem_ofPred_eq]
  decide

/-- The I-move at `01` turns `{001, 011}` into `{010, 011}`. -/
example : fMove ![0, 1] {x : Fin 3 → Fin 2 | x = ![0, 0, 1] ∨ x = ![0, 1, 1]} =
    {x | x = ![0, 1, 0] ∨ x = ![0, 1, 1]} := by
  ext x
  simp only [fMove, Set.mem_union, Set.mem_sdiff, mem_leftCompanions_iff,
    mem_rightCompanions_iff, Set.mem_ofPred_eq]
  revert x
  decide

/-- Where the F-move at `0` is valid there is no I-move at `0`. -/
example : ¬ IsValidIMove ![0] {x : Fin 2 → Fin 2 | x ≠ ![0, 1]} := by
  simp only [IsValidIMove, leftCompanions, rightCompanions, Set.range_subset_iff,
    Set.mem_ofPred_eq]
  decide

/-- At the homopolymer word `0`, the set `{00, 01, 11}` contains the left companion `00` and misses
`10`, yet it holds all right companions of `0`: an RF-move, not an I-move. -/
example : ¬ IsValidIMove ![0] {x : Fin 2 → Fin 2 | x ≠ ![1, 0]} := by
  simp only [IsValidIMove, leftCompanions, rightCompanions, Set.range_subset_iff,
    Set.mem_ofPred_eq]
  decide

/-- Without one of `101` or `011` the I-move at `01` is not valid. -/
example : ¬ IsValidIMove ![0, 1] {x : Fin 3 → Fin 2 | x = ![0, 0, 1]} := by
  simp only [IsValidIMove, leftCompanions, rightCompanions, Set.range_subset_iff,
    Set.mem_ofPred_eq]
  decide

/-- The binary I-move at `01` adds exactly one right companion, `010`. -/
example : (rightCompanions ![0, 1] \ {x : Fin 3 → Fin 2 | x = ![0, 0, 1] ∨ x = ![0, 1, 1]}).ncard
    = 1 := by
  have h : rightCompanions ![0, 1] \ {x : Fin 3 → Fin 2 | x = ![0, 0, 1] ∨ x = ![0, 1, 1]} =
      {![0, 1, 0]} := by
    ext x
    simp only [Set.mem_sdiff, mem_rightCompanions_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    revert x
    decide
  rw [h, Set.ncard_singleton]

/-- The bound of `ncard_rightCompanions_sdiff_le_one` on that I-move. -/
example : (rightCompanions ![0, 1] \ {x : Fin 3 → Fin 2 | x = ![0, 0, 1] ∨ x = ![0, 1, 1]}).ncard
    ≤ 1 :=
  ncard_rightCompanions_sdiff_le_one isValidIMove_ex

/-! ### The minimum decycling sets of binary words of length two -/

/- For words of length 2 the imaginary part of the Mykkeltveit embedding vanishes. -/
theorem im_two (x : Fin 2 → Fin σ) : embeddingIm x = 0 := by
  have s1 : Real.sin (2 * Real.pi * (((1 : Fin 2) : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (((1 : Fin 2) : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi by
      norm_num]
    exact Real.sin_pi
  rw [embeddingIm, Fin.sum_univ_two, s1]
  simp

/- Mykkeltveit's set of binary words of length 2 is `{00, 01, 11}`. -/
theorem mykkeltveitSet_two : mykkeltveitSet 2 2 = {x : Fin 2 → Fin 2 | x ≠ ![1, 0]} := by
  ext x
  rw [← mdsMembership_eq_true_iff, Set.mem_ofPred_eq]
  unfold mdsMembership
  rw [im_two, im_two]
  simp only [lt_self_iff_false, ↓reduceIte, and_self]
  revert x
  decide

/- `{00, 01, 11}` is a minimum decycling set. -/
theorem isMinimumDecyclingSet_ne_10 :
    IsMinimumDecyclingSet {x : Fin 2 → Fin 2 | x ≠ ![1, 0]} :=
  mykkeltveitSet_two ▸ mykkeltveitSet_isMinimumDecyclingSet

/- The left companions `01`, `11` of `1` lie in `{00, 01, 11}`. -/
theorem leftCompanions_one_subset :
    leftCompanions ![1] ⊆ {x : Fin 2 → Fin 2 | x ≠ ![1, 0]} := by
  rintro x ⟨a, rfl⟩
  revert a
  decide

/- `{00, 10, 11}`, the F-move of `{00, 01, 11}` at `1`, is a minimum decycling set. -/
theorem isMinimumDecyclingSet_ne_01 :
    IsMinimumDecyclingSet {x : Fin 2 → Fin 2 | x ≠ ![0, 1]} :=
  fMove_one ▸ IsMinimumDecyclingSet.fMove isMinimumDecyclingSet_ne_10 leftCompanions_one_subset

/-- Proposition 1 in `{00, 10, 11}`: it holds `lc(0) = {00, 10}` and `rc(1) = {10, 11}`. -/
example : leftCompanions ![0] ⊆ {x : Fin 2 → Fin 2 | x ≠ ![0, 1]} ∧
    rightCompanions ![1] ⊆ {x : Fin 2 → Fin 2 | x ≠ ![0, 1]} := by
  constructor <;> rintro x ⟨a, rfl⟩ <;> revert a <;> decide

/-- Proposition 1 gives both moves in `{00, 10, 11}`. -/
example : (∃ f, leftCompanions f ⊆ {x : Fin 2 → Fin 2 | x ≠ ![0, 1]}) ∧
    ∃ f', rightCompanions f' ⊆ {x : Fin 2 → Fin 2 | x ≠ ![0, 1]} :=
  IsMinimumDecyclingSet.exists_leftCompanions_subset_and_rightCompanions_subset (by norm_num)
    isMinimumDecyclingSet_ne_01

/-- Over the empty alphabet the empty set is decycling but contains no right-companion set: no word
of length one exists, so Proposition 1 needs `0 < σ`. -/
example : IsDecyclingSet (∅ : Set (Fin 2 → Fin 0)) ∧
    ¬ ∃ f : Fin 1 → Fin 0, rightCompanions f ⊆ ∅ :=
  ⟨fun _ c _ => (c 0 0).elim0, fun ⟨f, _⟩ => (f 0).elim0⟩

/-- A minimum decycling set of binary words of length two never holds both rotations `01` and
`10`. -/
example (M : Set (Fin 2 → Fin 2)) (hM : IsMinimumDecyclingSet M) :
    ¬ ((![0, 1] : Fin 2 → Fin 2) ∈ M ∧ (![1, 0] : Fin 2 → Fin 2) ∈ M) := by
  rintro ⟨h01, h10⟩
  have hrot : (![0, 1] : Fin 2 → Fin 2) ∈ tupleRotationOrbit (![1, 0] : Fin 2 → Fin 2) := by
    have h := snoc_mem_tupleRotationOrbit_cons (![0] : Fin 1 → Fin 2) 1
    rwa [show (Fin.snoc ![0] 1 : Fin 2 → Fin 2) = ![0, 1] by decide,
      show (Fin.cons 1 ![0] : Fin 2 → Fin 2) = ![1, 0] by decide] at h
  exact absurd (IsMinimumDecyclingSet.eq_of_mem_tupleRotationOrbit hM h10 h01 hrot) (by decide)

/-- Exactly one rotation of `01` lies in `{00, 01, 11}`. -/
example : ∃! y, y ∈ tupleRotationOrbit (![0, 1] : Fin 2 → Fin 2) ∧
    y ∈ {x : Fin 2 → Fin 2 | x ≠ ![1, 0]} :=
  IsMinimumDecyclingSet.existsUnique_mem_tupleRotationOrbit isMinimumDecyclingSet_ne_10 _

/-- `{00, 01, 11}` has three words, one per necklace `{00}`, `{01, 10}`, `{11}`. -/
example : (Set.range (tupleRotationOrbit : (Fin 2 → Fin 2) → Set (Fin 2 → Fin 2))).ncard = 3 := by
  rw [← IsMinimumDecyclingSet.ncard_eq isMinimumDecyclingSet_ne_10]
  have : {x : Fin 2 → Fin 2 | x ≠ ![1, 0]} = {![0, 0], ![0, 1], ![1, 1]} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x
    decide
  rw [this, Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]

/-- The RF-move at `1` undoes the F-move at `1` in `{00, 01, 11}`. -/
example : rfMove ![1] (fMove ![1] {x : Fin 2 → Fin 2 | x ≠ ![1, 0]}) =
    {x : Fin 2 → Fin 2 | x ≠ ![1, 0]} :=
  rfMove_fMove isMinimumDecyclingSet_ne_10 leftCompanions_one_subset

/-- The F-move at `1` undoes the RF-move at `1` in `{00, 10, 11}`, which holds `rc(1)`. -/
example : fMove ![1] (rfMove ![1] {x : Fin 2 → Fin 2 | x ≠ ![0, 1]}) =
    {x : Fin 2 → Fin 2 | x ≠ ![0, 1]} :=
  fMove_rfMove isMinimumDecyclingSet_ne_01 (by rintro x ⟨a, rfl⟩; revert a; decide)

/-- In a non-minimum set the RF-move need not undo the F-move: from all four words, the F-move and
RF-move at `0` lose `01`. -/
example : rfMove ![0] (fMove ![0] (Set.univ : Set (Fin 2 → Fin 2))) ≠ Set.univ := by
  intro h
  have : (![0, 1] : Fin 2 → Fin 2) ∈ rfMove ![0] (fMove ![0] Set.univ) := by
    rw [h]
    exact Set.mem_univ _
  simp only [rfMove, fMove, Set.mem_union, Set.mem_sdiff, mem_leftCompanions_iff,
    mem_rightCompanions_iff, Set.mem_univ] at this
  revert this
  decide

/-- The F-move at `1` and the RF-move at `0` preserve minimality here: both results are
minimum. -/
example : IsMinimumDecyclingSet (fMove ![1] {x : Fin 2 → Fin 2 | x ≠ ![1, 0]}) ∧
    IsMinimumDecyclingSet (rfMove ![0] {x : Fin 2 → Fin 2 | x ≠ ![1, 0]}) :=
  ⟨IsMinimumDecyclingSet.fMove isMinimumDecyclingSet_ne_10 leftCompanions_one_subset,
    IsMinimumDecyclingSet.rfMove isMinimumDecyclingSet_ne_10
      (by rintro x ⟨a, rfl⟩; revert a; decide)⟩

/-- The I-move preservation theorem applies to every valid I-move of a minimum decycling set. -/
example (M : Set (Fin 3 → Fin 2)) (hM : IsMinimumDecyclingSet M) (h : IsValidIMove ![0, 1] M) :
    IsMinimumDecyclingSet (fMove ![0, 1] M) :=
  IsMinimumDecyclingSet.fMove_of_isValidIMove hM h

/-- Lemma 1 fails for equal words: the F-move at `0` is valid in the minimum decycling set
`{00, 10, 11}` but not in its result `{00, 01, 11}`. -/
example : leftCompanions ![0] ⊆ {x : Fin 2 → Fin 2 | x ≠ ![0, 1]} ∧
    ¬ leftCompanions ![0] ⊆ fMove ![0] {x : Fin 2 → Fin 2 | x ≠ ![0, 1]} := by
  rw [fMove_zero]
  simp only [leftCompanions, Set.range_subset_iff, Set.mem_ofPred_eq]
  decide

/-- Lemma 1 needs minimality: in the set of all four words the valid F-moves at `0` and `1` do not
commute (`10` is in one result only). -/
example : fMove ![1] (fMove ![0] (Set.univ : Set (Fin 2 → Fin 2))) ≠
    fMove ![0] (fMove ![1] Set.univ) := by
  intro h
  have := congrArg (fun S => (![1, 0] : Fin 2 → Fin 2) ∈ S) h
  simp only [fMove, Set.mem_union, Set.mem_sdiff, mem_leftCompanions_iff,
    mem_rightCompanions_iff, Set.mem_univ, eq_iff_iff] at this
  revert this
  decide

/-! ### Window guarantee and remaining path length -/

/-- The set of constant words is not decycling, so no window guarantee: some walk of every length
avoids it. -/
example (l : ℕ) : ¬ HitsWalks {x : Fin 2 → Fin 2 | x 0 = x 1} l := by
  have h : ¬ IsDecyclingSet {x : Fin 2 → Fin 2 | x 0 = x 1} := fun h => by
    obtain ⟨j, hj, hmem⟩ := h 2 _ (isClosedWalk_rotations (![0, 1] : Fin 2 → Fin 2))
    interval_cases j <;> revert hmem <;> decide
  exact fun hl => h (isDecyclingSet_iff_exists_hitsWalks.2 ⟨l, hl⟩)

/- Every walk with a vertex meets the set of all words, so its remaining path length is `0`. -/
theorem remainingPathLength_univ : remainingPathLength (Set.univ : Set (Fin 2 → Fin 2)) = 0 := by
  have h : {l | ¬ HitsWalks (Set.univ : Set (Fin 2 → Fin 2)) l} = Set.Iic 0 := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, Nat.le_zero]
    constructor
    · intro hl
      by_contra h0
      exact hl fun v _ => ⟨⟨0, by omega⟩, trivial⟩
    · rintro rfl h
      obtain ⟨i, -⟩ := h Fin.elim0 fun i h => by omega
      exact i.elim0
  unfold remainingPathLength
  rw [h, csSup_Iic]

/- The walks of the de Bruijn graph that meet `{00, 01, 11}` are exactly those with at least two
vertices: the longest walk avoiding it is the single word `10`. -/
theorem hitsWalks_ne_10_iff (l : ℕ) :
    HitsWalks {x : Fin 2 → Fin 2 | x ≠ ![1, 0]} l ↔ 2 ≤ l := by
  constructor
  · intro h
    by_contra hl
    push Not at hl
    obtain ⟨i, hi⟩ := h (fun _ => ![1, 0]) fun i hi => by omega
    exact hi rfl
  · intro hl v hv
    by_contra hno
    push Not at hno
    simp only [Set.mem_ofPred_eq, not_not] at hno
    have := hv 0 (by omega)
    rw [hno ⟨0, by omega⟩, hno ⟨0 + 1, by omega⟩] at this
    revert this
    unfold IsDeBruijnArc
    decide

/- The remaining path length of `{00, 01, 11}` is `1`, computed from the definition. -/
theorem remainingPathLength_ne_10 :
    remainingPathLength {x : Fin 2 → Fin 2 | x ≠ ![1, 0]} = 1 := by
  have h : {l | ¬ HitsWalks {x : Fin 2 → Fin 2 | x ≠ ![1, 0]} l} = Set.Iic 1 := by
    ext l
    simp only [Set.mem_ofPred_eq, hitsWalks_ne_10_iff, Set.mem_Iic]
    omega
  unfold remainingPathLength
  rw [h, csSup_Iic]

/- The walks of the de Bruijn graph that meet `{00, 10, 11}` are exactly those with at least two
vertices: the longest walk avoiding it is the single word `01`. -/
theorem hitsWalks_ne_01_iff (l : ℕ) :
    HitsWalks {x : Fin 2 → Fin 2 | x ≠ ![0, 1]} l ↔ 2 ≤ l := by
  constructor
  · intro h
    by_contra hl
    push Not at hl
    obtain ⟨i, hi⟩ := h (fun _ => ![0, 1]) fun i hi => by omega
    exact hi rfl
  · intro hl v hv
    by_contra hno
    push Not at hno
    simp only [Set.mem_ofPred_eq, not_not] at hno
    have := hv 0 (by omega)
    rw [hno ⟨0, by omega⟩, hno ⟨0 + 1, by omega⟩] at this
    revert this
    unfold IsDeBruijnArc
    decide

/-- The remaining path length of the other minimum decycling set `{00, 10, 11}` is `1` as well. -/
example : remainingPathLength {x : Fin 2 → Fin 2 | x ≠ ![0, 1]} = 1 := by
  have h : {l | ¬ HitsWalks {x : Fin 2 → Fin 2 | x ≠ ![0, 1]} l} = Set.Iic 1 := by
    ext l
    simp only [Set.mem_ofPred_eq, hitsWalks_ne_01_iff, Set.mem_Iic]
    omega
  unfold remainingPathLength
  rw [h, csSup_Iic]

/-- The window guarantee of `{00, 01, 11}`: windows of `w` words meet it exactly when
`1 < w`. -/
example (w : ℕ) : HitsWalks {x : Fin 2 → Fin 2 | x ≠ ![1, 0]} w ↔ 1 < w := by
  rw [IsDecyclingSet.hitsWalks_iff_remainingPathLength_lt isMinimumDecyclingSet_ne_10.1,
    remainingPathLength_ne_10]

/-- The F-move at `0` raises the remaining path length of all four words by exactly one, so the
bound of `remainingPathLength_fMove_le` is attained. -/
example : remainingPathLength (fMove ![0] (Set.univ : Set (Fin 2 → Fin 2))) =
    remainingPathLength (Set.univ : Set (Fin 2 → Fin 2)) + 1 := by
  have : fMove ![0] (Set.univ : Set (Fin 2 → Fin 2)) = {x | x ≠ ![1, 0]} := by
    ext x
    simp only [fMove, Set.mem_union, Set.mem_sdiff, mem_leftCompanions_iff,
      mem_rightCompanions_iff, Set.mem_univ, Set.mem_ofPred_eq, true_and]
    revert x
    decide
  rw [this, remainingPathLength_ne_10, remainingPathLength_univ]

/-- Walks avoiding a decycling set repeat no vertex. -/
example (v : Fin 3 → Fin 2 → Fin 2) (hv : IsDeBruijnWalk v)
    (hav : ∀ i, v i ∉ {x : Fin 2 → Fin 2 | x ≠ ![1, 0]}) : Function.Injective v :=
  IsDecyclingSet.injective_of_forall_not_mem isMinimumDecyclingSet_ne_10.1 hv hav

/-- The F-move and RF-move bounds on the remaining path length in `{00, 01, 11}`. -/
example : remainingPathLength {x : Fin 2 → Fin 2 | x ≠ ![1, 0]} ≤
      remainingPathLength (fMove ![1] {x : Fin 2 → Fin 2 | x ≠ ![1, 0]}) + 1 ∧
    remainingPathLength (rfMove ![0] {x : Fin 2 → Fin 2 | x ≠ ![1, 0]}) ≤
      remainingPathLength {x : Fin 2 → Fin 2 | x ≠ ![1, 0]} + 1 ∧
    remainingPathLength {x : Fin 2 → Fin 2 | x ≠ ![1, 0]} ≤
      remainingPathLength (rfMove ![0] {x : Fin 2 → Fin 2 | x ≠ ![1, 0]}) + 1 :=
  ⟨remainingPathLength_le_fMove isMinimumDecyclingSet_ne_10.1 leftCompanions_one_subset,
    remainingPathLength_rfMove_le isMinimumDecyclingSet_ne_10.1 _,
    remainingPathLength_le_rfMove isMinimumDecyclingSet_ne_10.1
      (by rintro x ⟨a, rfl⟩; revert a; decide)⟩

/-- The I-move bound with no added right companion: the F-move at `0` of all four words. -/
example : remainingPathLength (Set.univ : Set (Fin 2 → Fin 2)) ≤
    (0 + 1) * remainingPathLength (fMove ![0] (Set.univ : Set (Fin 2 → Fin 2))) + 0 :=
  remainingPathLength_le_fMove_of_ncard_le (fun _ _ hc => ⟨0, hc.1, trivial⟩) _
    (by simp)

/-- Over the binary alphabet a valid I-move keeps about half the remaining path length. -/
example (M : Set (Fin 3 → Fin 2)) (hM : IsDecyclingSet M) (h : IsValidIMove ![0, 1] M) :
    remainingPathLength M ≤ 2 * remainingPathLength (fMove ![0, 1] M) + 1 :=
  remainingPathLength_le_two_mul_fMove_add_one hM h

/-! ### The two minimum decycling sets of binary words of length two -/

/- The minimum decycling sets of binary words of length 2 are `{00, 01, 11}` and `{00, 10, 11}`. -/
theorem eq_or_eq_of_isMinimumDecyclingSet {M : Set (Fin 2 → Fin 2)}
    (hM : IsMinimumDecyclingSet M) :
    M = {x | x ≠ ![1, 0]} ∨ M = {x | x ≠ ![0, 1]} := by
  have horb : ∀ x y : Fin 2 → Fin 2, y ∈ tupleRotationOrbit x ↔ y = x ∨ y = ![x 1, x 0] := by
    intro x y
    rw [tupleRotationOrbit_eq_shifts (by norm_num), Set.mem_ofPred_eq]
    revert x y
    decide
  have hall : ∀ x : Fin 2 → Fin 2, x = ![0, 0] ∨ x = ![0, 1] ∨ x = ![1, 0] ∨ x = ![1, 1] := by
    decide
  have h00 : (![0, 0] : Fin 2 → Fin 2) ∈ M := by
    obtain ⟨y, hy, hyM⟩ := hM.1.exists_mem_orbit ![0, 0]
    rcases (horb _ _).1 hy with rfl | rfl <;> exact hyM
  have h11 : (![1, 1] : Fin 2 → Fin 2) ∈ M := by
    obtain ⟨y, hy, hyM⟩ := hM.1.exists_mem_orbit ![1, 1]
    rcases (horb _ _).1 hy with rfl | rfl <;> exact hyM
  obtain ⟨y, ⟨hy, hyM⟩, huniq⟩ :=
    IsMinimumDecyclingSet.existsUnique_mem_tupleRotationOrbit hM ![0, 1]
  have h01 : (![0, 1] : Fin 2 → Fin 2) ∈ tupleRotationOrbit ![0, 1] := (horb _ _).2 (Or.inl rfl)
  have h10 : (![1, 0] : Fin 2 → Fin 2) ∈ tupleRotationOrbit ![0, 1] := (horb _ _).2 (Or.inr rfl)
  have hy' : y = ![0, 1] ∨ y = ![1, 0] := by
    rcases (horb _ _).1 hy with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans (by decide))
  rcases hy' with rfl | rfl
  · left
    have hn : (![1, 0] : Fin 2 → Fin 2) ∉ M := fun h =>
      absurd (huniq _ ⟨h10, h⟩) (by decide)
    ext x
    rcases hall x with rfl | rfl | rfl | rfl <;> simp only [Set.mem_ofPred_eq]
    · exact iff_of_true h00 (by decide)
    · exact iff_of_true hyM (by decide)
    · exact iff_of_false hn (by decide)
    · exact iff_of_true h11 (by decide)
  · right
    have hn : (![0, 1] : Fin 2 → Fin 2) ∉ M := fun h =>
      absurd (huniq _ ⟨h01, h⟩) (by decide)
    ext x
    rcases hall x with rfl | rfl | rfl | rfl <;> simp only [Set.mem_ofPred_eq]
    · exact iff_of_true h00 (by decide)
    · exact iff_of_false hn (by decide)
    · exact iff_of_true hyM (by decide)
    · exact iff_of_true h11 (by decide)

/-- The F-move at `1` joins the two minimum decycling sets of binary words of length 2. -/
example (M₁ M₂ : Set (Fin 2 → Fin 2)) (h₁ : IsMinimumDecyclingSet M₁)
    (h₂ : IsMinimumDecyclingSet M₂) (hne : M₁ ≠ M₂) :
    (M₂ = fMove ![1] M₁ ∧ leftCompanions ![1] ⊆ M₁) ∨
      (M₁ = fMove ![1] M₂ ∧ leftCompanions ![1] ⊆ M₂) := by
  rcases eq_or_eq_of_isMinimumDecyclingSet h₁ with rfl | rfl <;>
    rcases eq_or_eq_of_isMinimumDecyclingSet h₂ with rfl | rfl
  · exact absurd rfl hne
  · exact Or.inl ⟨fMove_one.symm, leftCompanions_one_subset⟩
  · exact Or.inr ⟨fMove_one.symm, leftCompanions_one_subset⟩
  · exact absurd rfl hne

end DomainsTest.Biology.ComputationalBiology.DecyclingSetFMoves
