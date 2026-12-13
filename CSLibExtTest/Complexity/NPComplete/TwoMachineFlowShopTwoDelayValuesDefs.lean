/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValuesDefs

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValues

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : TwoMachineFlowShopTwoDelayValuesInstance) :
    twoMachineFlowShopTwoDelayValuesDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoMachineFlowShopTwoDelayValuesFeasible i := by
  simp [twoMachineFlowShopTwoDelayValuesDec, bitDecode_bitEncode]

/-- Delay values `0` and `1`, one job with unit operations and delay `0`; bound `K`. -/
private abbrev one (K : ℕ) : TwoMachineFlowShopTwoDelayValuesInstance := (0, 1, [(1, 1, 0)], K)

/-- The job runs on `M₁` during `[0, 1)` and on `M₂` during `[1, 2)`. -/
private theorem one_two_feasible : TwoMachineFlowShopTwoDelayValuesFeasible (one 2) :=
  ⟨fun _ => 0, fun _ => 1, by decide, by decide, by decide, by decide⟩

/-- The operation on `M₂` must start after the one on `M₁` ends, so makespan `1` is too small. -/
private theorem one_one_infeasible : ¬ TwoMachineFlowShopTwoDelayValuesFeasible (one 1) := by
  rintro ⟨σ₁, σ₂, hK, -, -, hdel⟩
  have h1 : σ₂ 0 + 1 ≤ 1 := hK 0 (by decide)
  have h2 : σ₁ 0 + 1 + 0 ≤ σ₂ 0 := hdel 0 (by decide)
  omega

/-- The decision problem accepts the encoding of `one 2`. -/
example : twoMachineFlowShopTwoDelayValuesDec (bitEncode (one 2)) = true := by
  have hw : WellFormed (one 2) := by unfold WellFormed; decide
  simp [twoMachineFlowShopTwoDelayValuesDec, bitDecode_bitEncode, hw, one_two_feasible]

/-- It rejects the encoding of the well-formed instance `one 1`. -/
example : WellFormed (one 1) ∧
    twoMachineFlowShopTwoDelayValuesDec (bitEncode (one 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [twoMachineFlowShopTwoDelayValuesDec, bitDecode_bitEncode, one_one_infeasible]

/-- The delay `l = 1` separates the two operations: makespan `3`, with `M₂` starting at `2`. -/
example : TwoMachineFlowShopTwoDelayValuesFeasible (0, 1, [(1, 1, 1)], 3) ∧
    ¬ TwoMachineFlowShopTwoDelayValuesFeasible (0, 1, [(1, 1, 1)], 2) := by
  refine ⟨⟨fun _ => 0, fun _ => 2, by decide, by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨σ₁, σ₂, hK, -, -, hdel⟩
  have h1 : σ₂ 0 + 1 ≤ 2 := hK 0 (by decide)
  have h2 : σ₁ 0 + 1 + 1 ≤ σ₂ 0 := hdel 0 (by decide)
  omega

/-- Two jobs share `M₁`: their operations there do not overlap. -/
example : ¬ TwoMachineFlowShopTwoDelayValuesFeasible (0, 1, [(1, 1, 0), (1, 1, 0)], 2) := by
  rintro ⟨σ₁, σ₂, hK, hM₁, -, hdel⟩
  have a : σ₂ 0 + 1 ≤ 2 := hK 0 (by decide)
  have b : σ₂ 1 + 1 ≤ 2 := hK 1 (by decide)
  have c : σ₁ 0 + 1 + 0 ≤ σ₂ 0 := hdel 0 (by decide)
  have d : σ₁ 1 + 1 + 0 ≤ σ₂ 1 := hdel 1 (by decide)
  have e : σ₁ 0 + 1 ≤ σ₁ 1 ∨ σ₁ 1 + 1 ≤ σ₁ 0 := hM₁ 0 (by decide) 1 (by decide) (by decide)
  omega

/-- Malformed: a job delay of `5`, neither `T₁ = 0` nor `T₂ = 1`. The feasibility predicate
alone accepts the instance, so `WellFormed` is what rejects it. -/
example : TwoMachineFlowShopTwoDelayValuesFeasible (0, 1, [(1, 1, 5)], 7) ∧
    ¬ WellFormed ((0, 1, [(1, 1, 5)], 7) : TwoMachineFlowShopTwoDelayValuesInstance) ∧
    twoMachineFlowShopTwoDelayValuesDec
      (bitEncode ((0, 1, [(1, 1, 5)], 7) : TwoMachineFlowShopTwoDelayValuesInstance)) =
        false := by
  have hw : ¬ WellFormed ((0, 1, [(1, 1, 5)], 7) : TwoMachineFlowShopTwoDelayValuesInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, fun _ => 6, by decide, by decide, by decide, by decide⟩, hw, ?_⟩
  simp [twoMachineFlowShopTwoDelayValuesDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoMachineFlowShopTwoDelayValuesDec [true] = false := by
  have h : bitDecode (α := TwoMachineFlowShopTwoDelayValuesInstance) [true] = none := rfl
  simp [twoMachineFlowShopTwoDelayValuesDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValues
