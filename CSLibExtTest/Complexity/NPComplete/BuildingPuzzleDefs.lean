/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BuildingPuzzleDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.BuildingPuzzle

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open LatinSquareCompletion

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : BuildingPuzzleInstance) :
    buildingPuzzleDec (bitEncode i) = true ↔ WellFormed i ∧ BuildingPuzzleFeasible i := by
  simp [buildingPuzzleDec, bitDecode_bitEncode]

/-- The `1 × 1` grid with a blank square and every Building number `1`. -/
private abbrev one : BuildingPuzzleInstance := ((1, [[0]]), ([1], [1], [1], [1]))

/-- The `2 × 2` blank grid with Building numbers `2` at both ends of column `0`. -/
private abbrev clash : BuildingPuzzleInstance :=
  ((2, [[0, 0], [0, 0]]), ([2, 0], [2, 0], [0, 0], [0, 0]))

/-- The `1 × 1` grid has one square. -/
private theorem fin_one_eq {i : BuildingPuzzleInstance} (hi : size i = 1) (a b : Fin (size i)) :
    a = b :=
  Fin.ext (by have := a.isLt; have := b.isLt; omega)

/-- On the `1 × 1` grid the height `1` satisfies every Building number `1`. -/
private theorem one_feasible : BuildingPuzzleFeasible one := by
  have e := fin_one_eq (i := one) rfl
  refine ⟨fun _ _ => 1, fun _ _ => ⟨le_rfl, le_rfl⟩, fun _ a b _ => e a b,
    fun _ a b _ => e a b, fun r c => Or.inl ?_, ?_, ?_, ?_, ?_⟩
  · rw [e r ⟨0, by decide⟩, e c ⟨0, by decide⟩]
    rfl
  all_goals
    intro x _
    rw [Finset.filter_true_of_mem fun y _ z hz => absurd hz (by rw [e y z]; exact lt_irrefl _)]
    rw [e x ⟨0, by decide⟩]
    rfl

/-- Column `0` of `clash` would have to increase from the top and from the bottom. -/
private theorem clash_not_feasible : ¬ BuildingPuzzleFeasible clash := by
  rintro ⟨h, -, -, -, -, htop, hbot, -, -⟩
  have h1 := htop ⟨0, by decide⟩ (by decide)
  have h2 := hbot ⟨0, by decide⟩ (by decide)
  have e1 := Finset.eq_univ_of_card _ (h1.trans (by decide))
  have e2 := Finset.eq_univ_of_card _ (h2.trans (by decide))
  have a := Finset.mem_univ (⟨1, by decide⟩ : Fin (size clash))
  rw [← e1, Finset.mem_filter] at a
  have b := Finset.mem_univ (⟨0, by decide⟩ : Fin (size clash))
  rw [← e2, Finset.mem_filter] at b
  have a' := a.2 ⟨0, by decide⟩ (Fin.mk_lt_mk.2 (by decide))
  have b' := b.2 ⟨1, by decide⟩ (Fin.mk_lt_mk.2 (by decide))
  omega

/-- The decision problem accepts the `1 × 1` grid with every Building number `1`. -/
example : buildingPuzzleDec (bitEncode one) = true :=
  (dec_bitEncode _).2 ⟨by
    refine ⟨by unfold LatinSquareCompletion.WellFormed; decide, ?_, ?_, rfl, rfl, rfl, rfl,
      by decide⟩ <;>
    (intro a ha b hb d hd hne; simp only [size] at ha hb hd; omega), one_feasible⟩

/-- It rejects `clash`, a well-formed grid whose column `0` sees two buildings from both ends. -/
example : WellFormed clash ∧ buildingPuzzleDec (bitEncode clash) = false :=
  ⟨by
    refine ⟨by unfold LatinSquareCompletion.WellFormed; decide, ?_, ?_, rfl, rfl, rfl, rfl,
      by decide⟩ <;>
    (intro a ha b hb d hd hne h0; simp only [size] at ha hb hd
     interval_cases a <;> interval_cases b <;> simp [entry] at h0), by
    simp [buildingPuzzleDec, bitDecode_bitEncode, clash_not_feasible]⟩

/-- It rejects a malformed feasible instance: with empty Building lists every number reads as
`0` (none), the height `1` fills the grid, and only the length check rejects it. -/
example : BuildingPuzzleFeasible (((1, [[0]]), ([], [], [], [])) : BuildingPuzzleInstance) ∧
    buildingPuzzleDec (bitEncode (((1, [[0]]), ([], [], [], [])) : BuildingPuzzleInstance)) =
      false := by
  have hw : ¬ WellFormed (((1, [[0]]), ([], [], [], [])) : BuildingPuzzleInstance) := fun h =>
    absurd h.2.2.2.1 (by decide)
  have e := fin_one_eq (i := (((1, [[0]]), ([], [], [], [])) : BuildingPuzzleInstance)) rfl
  refine ⟨⟨fun _ _ => 1, fun _ _ => ⟨le_rfl, le_rfl⟩, fun _ a b _ => e a b,
    fun _ a b _ => e a b, fun r c => Or.inl (by rw [e r ⟨0, by decide⟩, e c ⟨0, by decide⟩]; rfl),
    ?_, ?_, ?_, ?_⟩, by
    simp [buildingPuzzleDec, bitDecode_bitEncode, hw]⟩ <;>
  · intro x hx
    simp at hx

/-- Malformed: the entry `1` repeats in a row of the grid. -/
example : ¬ WellFormed (((2, [[1, 1], [0, 0]]), ([0, 0], [0, 0], [0, 0], [0, 0])) :
    BuildingPuzzleInstance) := fun h =>
  absurd (h.2.1 0 (by decide) 0 (by decide) 1 (by decide) (by decide) (by decide)) (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : buildingPuzzleDec [true] = false := by
  have h : bitDecode (α := BuildingPuzzleInstance) [true] = none := rfl
  simp [buildingPuzzleDec, h]

end MetaMathlibExt.Complexity.NPComplete.BuildingPuzzle
