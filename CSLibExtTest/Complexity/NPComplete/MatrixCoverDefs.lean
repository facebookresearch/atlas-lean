/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MatrixCoverDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.MatrixCover

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MatrixCoverInstance) :
    matrixCoverDec (bitEncode i) = true ↔ WellFormed i ∧ MatrixCoverFeasible i := by
  simp [matrixCoverDec, bitDecode_bitEncode]

/-- The `1 × 1` matrix `(1)` with bound `1 - 0 = 1`: `f = 1` gives `1 ≤ 1`, so the decision problem
accepts. -/
example : matrixCoverDec (bitEncode ((1, [[1]], (1, 0)) : MatrixCoverInstance)) = true := by
  have hw : WellFormed ((1, [[1]], (1, 0)) : MatrixCoverInstance) := by unfold WellFormed; decide
  have hf : MatrixCoverFeasible ((1, [[1]], (1, 0)) : MatrixCoverInstance) :=
    ⟨fun _ => 1, fun _ _ => Or.inl rfl, by simp⟩
  simp [matrixCoverDec, bitDecode_bitEncode, hw, hf]

/-- With bound `0 - 0 = 0`, the sum `1 · f(0)²` is `1` for both signs: the decision problem
rejects. -/
example : WellFormed ((1, [[1]], (0, 0)) : MatrixCoverInstance) ∧
    matrixCoverDec (bitEncode ((1, [[1]], (0, 0)) : MatrixCoverInstance)) = false := by
  have hf : ¬ MatrixCoverFeasible ((1, [[1]], (0, 0)) : MatrixCoverInstance) := by
    rintro ⟨f, hf, hsum⟩
    simp only [Finset.sum_range_one] at hsum
    rcases hf 0 (by decide) with h | h <;> simp [h] at hsum
  exact ⟨by unfold WellFormed; decide, by simp [matrixCoverDec, bitDecode_bitEncode, hf]⟩

/-- The bound is the integer `0 - 2 = -2`: the off-diagonal matrix with signs `1, -1` sums to `-2`,
so the decision problem accepts. -/
example : matrixCoverDec (bitEncode ((2, [[0, 1], [1, 0]], (0,
    2)) : MatrixCoverInstance)) = true := by
  have hw : WellFormed ((2, [[0, 1], [1, 0]], (0, 2)) : MatrixCoverInstance) :=
      by unfold WellFormed; decide
  have hf : MatrixCoverFeasible ((2, [[0, 1], [1, 0]], (0, 2)) : MatrixCoverInstance) := by
    refine ⟨fun j => if j = 0 then 1 else -1, fun j hj => ?_, ?_⟩
    · by_cases h : j = 0 <;> simp [h]
    · simp [Finset.sum_range_succ]
  simp [matrixCoverDec, bitDecode_bitEncode, hw, hf]

/-- A row longer than `n` is malformed, though the sum reads only the first `n` columns. -/
example : MatrixCoverFeasible ((1, [[1, 5]], (1, 0)) : MatrixCoverInstance) ∧
    ¬ WellFormed ((1, [[1, 5]], (1, 0)) : MatrixCoverInstance) :=
  ⟨⟨fun _ => 1, fun _ _ => Or.inl rfl, by simp⟩, by unfold WellFormed; decide⟩

/-- An extra row is malformed, though the sum reads only the first `n` rows. -/
example : MatrixCoverFeasible ((1, [[1], [7]], (1, 0)) : MatrixCoverInstance) ∧
    ¬ WellFormed ((1, [[1], [7]], (1, 0)) : MatrixCoverInstance) :=
  ⟨⟨fun _ => 1, fun _ _ => Or.inl rfl, by simp⟩, by unfold WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : matrixCoverDec [true] = false := by
  have h : bitDecode (α := MatrixCoverInstance) [true] = none := rfl
  simp [matrixCoverDec, h]

end MetaMathlibExt.Complexity.NPComplete.MatrixCover
