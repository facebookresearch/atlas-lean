/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipleSequenceAlignmentSPScoreDefs
import Mathlib.Algebra.Order.BigOperators.Group.List

namespace MetaMathlibExt.Complexity.NPComplete.MultipleSequenceAlignmentSPScore

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MultipleSequenceAlignmentSPScoreInstance) :
    multipleSequenceAlignmentSPScoreDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipleSequenceAlignmentSPScoreFeasible i := by
  simp [multipleSequenceAlignmentSPScoreDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := MultipleSequenceAlignmentSPScoreInstance

open Cslib.Algorithms.Lean (MSAlignment IsMSAlignment msaScore columnSP columnScore pairFinset)

/-- Equal letters score `0` and distinct letters `1`. -/
example : unitScore true true = 0 ∧ unitScore true false = 1 := by decide

/-- Every instance is well formed. -/
example (i : Inst) : WellFormed i := trivial

/-- Two copies of `1`, bound `0`. -/
private abbrev yes : MultipleSequenceAlignmentSPScoreInstance := ([[true], [true]], 0)

/-- The strings `1` and `0`, bound `0`. -/
private abbrev no : MultipleSequenceAlignmentSPScoreInstance := ([[true], [false]], 0)

/-- Aligning the two `1`s in one column scores `0`. -/
private theorem yes_feasible : MultipleSequenceAlignmentSPScoreFeasible yes :=
  ⟨[fun _ => some true], by unfold IsMSAlignment; decide, by decide⟩

/-- The decision problem accepts `yes`. -/
example : multipleSequenceAlignmentSPScoreDec (bitEncode yes) = true :=
  (dec_bitEncode _).2 ⟨trivial, yes_feasible⟩

/-- A column scores `0` or `1` under the unit metric with gap score `1`. -/
private theorem columnScore_nonneg (x y : Option Bool) : 0 ≤ columnScore unitScore 1 (x, y) := by
  rcases x with _ | a <;> rcases y with _ | b <;> simp only [columnScore, unitScore] <;>
    first | decide | (split_ifs <;> decide)

/-- With two rows, the SP-score of a column is the score of its pair of entries. -/
private theorem columnSP_two (col : Fin 2 → Option Bool) :
    columnSP unitScore 1 col = columnScore unitScore 1 (col 0, col 1) := by
  have : pairFinset 2 = {(0, 1)} := by decide
  rw [columnSP, this, Finset.sum_singleton]

/-- The column holding the `1` of the first string holds no `1` in the second, so it scores `1`,
and no column scores below `0`: every alignment of `1` and `0` scores at least `1`. -/
private theorem no_infeasible : ¬ MultipleSequenceAlignmentSPScoreFeasible no := by
  rintro ⟨A, ⟨-, hrows⟩, hscore⟩
  have h0 := hrows 0
  have h1 := hrows 1
  change (A.map fun col => col 0).filterMap id = [true] at h0
  change (A.map fun col => col 1).filterMap id = [false] at h1
  obtain ⟨c, hcA, hc0⟩ : ∃ c ∈ A, c 0 = some true := by
    have : true ∈ (A.map fun col => col 0).filterMap id := by rw [h0]; simp
    simpa using this
  have hc1 : c 1 ≠ some true := by
    intro h
    have : true ∈ (A.map fun col => col 1).filterMap id := List.mem_filterMap.2 ⟨c 1,
      List.mem_map.2 ⟨c, hcA, rfl⟩, h⟩
    rw [h1] at this
    simp at this
  have hcol : columnSP unitScore 1 c = 1 := by
    rw [columnSP_two, hc0]
    rcases h : c 1 with _ | b
    · rfl
    · cases b
      · rfl
      · exact absurd h hc1
  have hle := List.single_le_sum (l := A.map fun col => columnSP unitScore 1 col)
    (fun x hx => by
      obtain ⟨col, -, rfl⟩ := List.mem_map.1 hx
      rw [columnSP_two]
      exact columnScore_nonneg _ _) _ (List.mem_map.2 ⟨c, hcA, rfl⟩)
  have : msaScore unitScore 1 A = (A.map fun col => columnSP unitScore 1 col).sum := rfl
  change msaScore unitScore 1 A ≤ ((0 : ℕ) : ℤ) at hscore
  omega

/-- It rejects `no`. -/
example : multipleSequenceAlignmentSPScoreDec (bitEncode no) = false := by
  simp [multipleSequenceAlignmentSPScoreDec, bitDecode_bitEncode, no_infeasible]

/-- No strings: the empty alignment scores `0`, so the instance is accepted with bound `0`. -/
example : multipleSequenceAlignmentSPScoreDec (bitEncode (([], 0) : Inst)) = true :=
  (dec_bitEncode _).2 ⟨trivial, [], ⟨by simp, fun i => i.elim0⟩, by decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipleSequenceAlignmentSPScoreDec [true] = false := by
  have h : bitDecode (α := MultipleSequenceAlignmentSPScoreInstance) [true] = none := rfl
  simp [multipleSequenceAlignmentSPScoreDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipleSequenceAlignmentSPScore
