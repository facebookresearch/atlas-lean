/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumSumOfAlphaPowersDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSumOfAlphaPowers

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- For every exponent `α`, the decision problem accepts an encoding exactly when the instance
is well formed and feasible. -/
example (α : ℕ) (i : MinimumSumOfAlphaPowersInstance) :
    minimumSumOfAlphaPowersDec α (bitEncode i) = true ↔
      WellFormed i ∧ MinimumSumOfAlphaPowersFeasible α i := by
  simp [minimumSumOfAlphaPowersDec, bitDecode_bitEncode]

/-- Two elements of size `1`, `K = 2` sets, and the bound `J`. -/
private abbrev pair (J : ℕ) : MinimumSumOfAlphaPowersInstance := ([1, 1], 2, J)

/-- With `α = 2`, splitting the pair gives `1 + 1 = 2`. -/
private theorem pair_two_feasible : MinimumSumOfAlphaPowersFeasible 2 (pair 2) := by
  unfold MinimumSumOfAlphaPowersFeasible; decide

/-- With `α = 2`, every partition costs `2` or `4`. -/
private theorem pair_one_infeasible : ¬ MinimumSumOfAlphaPowersFeasible 2 (pair 1) := by
  unfold MinimumSumOfAlphaPowersFeasible; decide

/-- The decision problem for `α = 2` accepts the encoding of `pair 2`. -/
example : minimumSumOfAlphaPowersDec 2 (bitEncode (pair 2)) = true := by
  have hw : WellFormed (pair 2) := by unfold WellFormed; decide
  simp [minimumSumOfAlphaPowersDec, bitDecode_bitEncode, hw, pair_two_feasible]

/-- It rejects the encoding of the well-formed instance `pair 1`. -/
example : WellFormed (pair 1) ∧ minimumSumOfAlphaPowersDec 2 (bitEncode (pair 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [minimumSumOfAlphaPowersDec, bitDecode_bitEncode, pair_one_infeasible]

/-- The exponent is a parameter: with `α = 3` the split pair costs `2`, the joined pair `8`. -/
example : MinimumSumOfAlphaPowersFeasible 3 (pair 2) ∧
    ¬ MinimumSumOfAlphaPowersFeasible 3 (([1, 1], 1, 7) : MinimumSumOfAlphaPowersInstance) := by
  unfold MinimumSumOfAlphaPowersFeasible; decide

/-- Convention: with `α = 0` every set, empty or not, contributes `0 ^ 0 = 1` or `x ^ 0 = 1`, so
the sum is `K`. -/
example : MinimumSumOfAlphaPowersFeasible 0 (pair 2) ∧
    ¬ MinimumSumOfAlphaPowersFeasible 0 (pair 1) := by
  unfold MinimumSumOfAlphaPowersFeasible; decide

/-- Malformed: sizes `0`. The feasibility predicate alone accepts the instance. -/
example : MinimumSumOfAlphaPowersFeasible 2 ([0, 0], 1, 1) ∧
    ¬ WellFormed (([0, 0], 1, 1) : MinimumSumOfAlphaPowersInstance) ∧
    minimumSumOfAlphaPowersDec 2 (bitEncode (([0, 0], 1, 1) : MinimumSumOfAlphaPowersInstance)) =
      false := by
  have hw : ¬ WellFormed (([0, 0], 1, 1) : MinimumSumOfAlphaPowersInstance) := by
    unfold WellFormed; decide
  refine ⟨by unfold MinimumSumOfAlphaPowersFeasible; decide, hw, ?_⟩
  simp [minimumSumOfAlphaPowersDec, bitDecode_bitEncode, hw]

/-- Malformed: `K = 2` sets for one element. -/
example : ¬ WellFormed (([1], 2, 5) : MinimumSumOfAlphaPowersInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example (α : ℕ) : minimumSumOfAlphaPowersDec α [true] = false := by
  have h : bitDecode (α := MinimumSumOfAlphaPowersInstance) [true] = none := rfl
  simp [minimumSumOfAlphaPowersDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumSumOfAlphaPowers
