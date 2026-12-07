/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NumericalMatchingWithTargetSumsDefs

namespace MetaMathlibExt.Complexity.NPComplete.NumericalMatchingWithTargetSums

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : NumericalMatchingWithTargetSumsInstance) :
    numericalMatchingWithTargetSumsDec (bitEncode i) = true ↔
      WellFormed i ∧ NumericalMatchingWithTargetSumsFeasible i := by
  simp [numericalMatchingWithTargetSumsDec, bitDecode_bitEncode]

/-- `X = (1)`, `Y = (2)` and the target `B`. -/
private abbrev oneEach (B : ℕ) : NumericalMatchingWithTargetSumsInstance := ([1], [2], [B])

/-- `1 + 2 = 3`. -/
private theorem three_feasible : NumericalMatchingWithTargetSumsFeasible (oneEach 3) :=
  ⟨1, 1, by decide⟩

/-- The only permutations of one index give `1 + 2 = 3 ≠ 4`. -/
private theorem four_infeasible : ¬ NumericalMatchingWithTargetSumsFeasible (oneEach 4) := by
  rintro ⟨σ, τ, h⟩
  have hz : ∀ x : Fin (oneEach 4).1.length, x = 0 := by decide
  have h0 := h 0
  rw [hz (σ 0), hz (τ 0)] at h0
  exact absurd h0 (by decide)

/-- The decision problem accepts the encoding of `oneEach 3`. -/
example : numericalMatchingWithTargetSumsDec (bitEncode (oneEach 3)) = true := by
  have hw : WellFormed (oneEach 3) := by unfold WellFormed; decide
  simp [numericalMatchingWithTargetSumsDec, bitDecode_bitEncode, hw, three_feasible]

/-- It rejects the encoding of the well-formed instance `oneEach 4`. -/
example : WellFormed (oneEach 4) ∧
    numericalMatchingWithTargetSumsDec (bitEncode (oneEach 4)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [numericalMatchingWithTargetSumsDec, bitDecode_bitEncode, four_infeasible]

/-- The matching may permute `Y`: `(1, 2) + (3, 1) = (2, 5)` pairs `x₁` with `y₂` and `x₂` with
`y₁`. -/
example : NumericalMatchingWithTargetSumsFeasible ([1, 2], [3, 1], [2, 5]) :=
  ⟨1, Equiv.swap 0 1, by decide⟩

/-- The instance is three raw lists: `Y` may be shorter than `X`, and a missing entry reads as
`0` (`getD`), so the feasibility predicate alone accepts `X = (1)`, `Y = ()`, `B = (1)`. -/
example : NumericalMatchingWithTargetSumsFeasible ([1], [], [1]) ∧
    ¬ WellFormed (([1], [], [1]) : NumericalMatchingWithTargetSumsInstance) ∧
    numericalMatchingWithTargetSumsDec
      (bitEncode (([1], [], [1]) : NumericalMatchingWithTargetSumsInstance)) = false := by
  have hw : ¬ WellFormed (([1], [], [1]) : NumericalMatchingWithTargetSumsInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨1, 1, by decide⟩, hw,
    by simp [numericalMatchingWithTargetSumsDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a size `0`. -/
example : ¬ WellFormed (([0], [3], [3]) : NumericalMatchingWithTargetSumsInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : numericalMatchingWithTargetSumsDec [true] = false := by
  have h : bitDecode (α := NumericalMatchingWithTargetSumsInstance) [true] = none := rfl
  simp [numericalMatchingWithTargetSumsDec, h]

end MetaMathlibExt.Complexity.NPComplete.NumericalMatchingWithTargetSums
