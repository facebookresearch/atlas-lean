/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntegerKnapsackEqualSizeValueDefs

namespace MetaMathlibExt.Complexity.NPComplete.IntegerKnapsackEqualSizeValue

open UnboundedKnapsack (UnboundedKnapsackInstance UnboundedKnapsackFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : UnboundedKnapsackInstance) :
    integerKnapsackEqualSizeValueDec (bitEncode i) = true ↔
      WellFormed i ∧ UnboundedKnapsackFeasible i := by
  simp [integerKnapsackEqualSizeValueDec, bitDecode_bitEncode]

/-- One item of size and value `2`, capacity and bound `b`. -/
private abbrev oneItem (b : ℕ) : UnboundedKnapsackInstance := ([(2, 2)], b, b)

/-- Two copies fill the capacity `4` and reach the value `4`. -/
private theorem oneItem_four_feasible : UnboundedKnapsackFeasible (oneItem 4) :=
  ⟨[2], rfl, by decide, by decide⟩

/-- Copies of an item of size `2` weigh an even amount, so none weighs at most `3` and is worth
at least `3`. -/
private theorem oneItem_three_infeasible : ¬ UnboundedKnapsackFeasible (oneItem 3) := by
  rintro ⟨mult, -, h1, h2⟩
  simp only at h1 h2
  change mult.getD 0 0 * 2 ≤ 3 at h1
  change 3 ≤ mult.getD 0 0 * 2 at h2
  omega

/-- The decision problem accepts the encoding of `oneItem 4`. -/
example : integerKnapsackEqualSizeValueDec (bitEncode (oneItem 4)) = true := by
  have hw : WellFormed (oneItem 4) := by unfold WellFormed; decide
  simp [integerKnapsackEqualSizeValueDec, bitDecode_bitEncode, hw, oneItem_four_feasible]

/-- It rejects the encoding of the well-formed instance `oneItem 3`. -/
example : WellFormed (oneItem 3) ∧
    integerKnapsackEqualSizeValueDec (bitEncode (oneItem 3)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [integerKnapsackEqualSizeValueDec, bitDecode_bitEncode, oneItem_three_infeasible]

/-- The restriction: an item of size `1` and value `2`. INTEGER KNAPSACK accepts the instance,
this problem rejects it. -/
example : UnboundedKnapsack.unboundedKnapsackDec (bitEncode (([(1, 2)], 1, 2) :
      UnboundedKnapsackInstance)) = true ∧
    ¬ WellFormed (([(1, 2)], 1, 2) : UnboundedKnapsackInstance) ∧
    integerKnapsackEqualSizeValueDec (bitEncode (([(1, 2)], 1, 2) : UnboundedKnapsackInstance)) =
      false := by
  have hf : UnboundedKnapsackFeasible ([(1, 2)], 1, 2) := ⟨[1], rfl, by decide, by decide⟩
  have hw : ¬ WellFormed (([(1, 2)], 1, 2) : UnboundedKnapsackInstance) := by
    unfold WellFormed; decide
  refine ⟨by simp [UnboundedKnapsack.unboundedKnapsackDec, bitDecode_bitEncode, hf], hw, ?_⟩
  simp [integerKnapsackEqualSizeValueDec, bitDecode_bitEncode, hw]

/-- Malformed: an item of size `0`. -/
example : ¬ WellFormed (([(0, 0)], 1, 1) : UnboundedKnapsackInstance) := by
  unfold WellFormed; decide

/-- Malformed: the capacity `0`. -/
example : ¬ WellFormed (([(2, 2)], 0, 1) : UnboundedKnapsackInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : integerKnapsackEqualSizeValueDec [true] = false := by
  have h : bitDecode (α := UnboundedKnapsackInstance) [true] = none := rfl
  simp [integerKnapsackEqualSizeValueDec, h]

end MetaMathlibExt.Complexity.NPComplete.IntegerKnapsackEqualSizeValue
