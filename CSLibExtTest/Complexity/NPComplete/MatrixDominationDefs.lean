/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MatrixDominationDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MatrixDomination

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MatrixDominationInstance) :
    matrixDominationDec (bitEncode i) = true ↔ WellFormed i ∧ MatrixDominationFeasible i := by
  simp [matrixDominationDec, bitDecode_bitEncode]

/-- The `1 × 1` matrix `[1]` with bound `1`. -/
private abbrev one : MatrixDominationInstance := (1, [[true]], 1)

/-- The `2 × 2` identity matrix with bound `1`. -/
private abbrev id2 : MatrixDominationInstance := (2, [[true, false], [false, true]], 1)

/-- The non-zero entries of the `2 × 2` identity matrix are its diagonal. -/
private theorem id2_entry (r c : ℕ) : Entry id2 r c ↔ (r = 0 ∧ c = 0) ∨ (r = 1 ∧ c = 1) := by
  rcases r with _ | _ | r <;> rcases c with _ | _ | c <;> simp [Entry]

/-- One entry cannot dominate both diagonal entries of the identity matrix. -/
private theorem id2_not_feasible : ¬ MatrixDominationFeasible id2 := by
  rintro ⟨C, hC, hent, hdom⟩
  obtain ⟨p, hp, hp0⟩ := hdom 0 0 ((id2_entry 0 0).2 (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨q, hq, hq1⟩ := hdom 1 1 ((id2_entry 1 1).2 (Or.inr ⟨rfl, rfl⟩))
  have hpq : p = q := Finset.card_le_one.1 hC p hp q hq
  subst hpq
  have := (id2_entry _ _).1 (hent p hp)
  omega

/-- The decision problem accepts the matrix `[1]` with bound `1`. -/
example : matrixDominationDec (bitEncode one) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, {(0, 0)}, by simp, by simp [Entry],
    fun r c _ => ⟨(0, 0), by simp, by
      rcases r with _ | r
      · simp
      · rcases c with _ | c <;> simp_all [Entry]⟩⟩

/-- It rejects the `2 × 2` identity matrix with bound `1`, a well-formed instance. -/
example : WellFormed id2 ∧ matrixDominationDec (bitEncode id2) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [matrixDominationDec, bitDecode_bitEncode, id2_not_feasible]⟩

/-- It rejects a malformed feasible instance: the zero matrix needs no entry, and only the
requirement `0 < K` rejects the bound `0`. -/
example : MatrixDominationFeasible ((1, [[false]], 0) : MatrixDominationInstance) ∧
    matrixDominationDec (bitEncode ((1, [[false]], 0) : MatrixDominationInstance)) = false := by
  have hw : ¬ WellFormed ((1, [[false]], 0) : MatrixDominationInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨∅, by simp, by simp, fun r c h => ?_⟩, by
    simp [matrixDominationDec, bitDecode_bitEncode, hw]⟩
  rcases r with _ | r <;> rcases c with _ | c <;> simp [Entry] at h

/-- Malformed: a row of the wrong length. -/
example : ¬ WellFormed ((2, [[true, false], [true]], 1) : MatrixDominationInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : matrixDominationDec [true] = false := by
  have h : bitDecode (α := MatrixDominationInstance) [true] = none := rfl
  simp [matrixDominationDec, h]

end MetaMathlibExt.Complexity.NPComplete.MatrixDomination
