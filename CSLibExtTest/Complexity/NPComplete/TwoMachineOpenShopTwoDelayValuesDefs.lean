/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValuesDefs

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValues

open TwoMachineFlowShopTwoDelayValues (TwoMachineFlowShopTwoDelayValuesInstance WellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : TwoMachineFlowShopTwoDelayValuesInstance) :
    twoMachineOpenShopTwoDelayValuesDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoMachineOpenShopTwoDelayValuesFeasible i := by
  simp [twoMachineOpenShopTwoDelayValuesDec, bitDecode_bitEncode]

/-- Delay values `0` and `1`, one job with unit operations and delay `0`; bound `K`. -/
private abbrev one (K : ℕ) : TwoMachineFlowShopTwoDelayValuesInstance := (0, 1, [(1, 1, 0)], K)

/-- The job runs on `M₁` during `[0, 1)` and on `M₂` during `[1, 2)`. -/
private theorem one_two_feasible : TwoMachineOpenShopTwoDelayValuesFeasible (one 2) :=
  ⟨fun _ => 0, fun _ => 1, by decide, by decide, by decide, by decide⟩

/-- Makespan `1` puts both operations of the job at time `0`, in either order a conflict. -/
private theorem one_one_infeasible : ¬ TwoMachineOpenShopTwoDelayValuesFeasible (one 1) := by
  rintro ⟨σ₁, σ₂, hK, -, -, hdel⟩
  have h1 : σ₁ 0 + 1 ≤ 1 ∧ σ₂ 0 + 1 ≤ 1 := hK 0 (by decide)
  have h2 : σ₁ 0 + 1 + 0 ≤ σ₂ 0 ∨ σ₂ 0 + 1 + 0 ≤ σ₁ 0 := hdel 0 (by decide)
  omega

/-- The decision problem accepts the encoding of `one 2`. -/
example : twoMachineOpenShopTwoDelayValuesDec (bitEncode (one 2)) = true := by
  have hw : WellFormed (one 2) := by unfold WellFormed; decide
  simp [twoMachineOpenShopTwoDelayValuesDec, bitDecode_bitEncode, hw, one_two_feasible]

/-- It rejects the encoding of the well-formed instance `one 1`. -/
example : WellFormed (one 1) ∧
    twoMachineOpenShopTwoDelayValuesDec (bitEncode (one 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [twoMachineOpenShopTwoDelayValuesDec, bitDecode_bitEncode, one_one_infeasible]

/-- Either operation may come first: `M₂` during `[0, 1)`, then after the delay `1`, `M₁`
during `[2, 3)`. -/
example : TwoMachineOpenShopTwoDelayValuesFeasible (0, 1, [(1, 1, 1)], 3) :=
  ⟨fun _ => 2, fun _ => 0, by decide, by decide, by decide, by decide⟩

/-- In either order the delay `1` separates the operations, so makespan `2` fails. -/
example : ¬ TwoMachineOpenShopTwoDelayValuesFeasible (0, 1, [(1, 1, 1)], 2) := by
  rintro ⟨σ₁, σ₂, hK, -, -, hdel⟩
  have h1 : σ₁ 0 + 1 ≤ 2 ∧ σ₂ 0 + 1 ≤ 2 := hK 0 (by decide)
  have h2 : σ₁ 0 + 1 + 1 ≤ σ₂ 0 ∨ σ₂ 0 + 1 + 1 ≤ σ₁ 0 := hdel 0 (by decide)
  omega

/-- Malformed: a job delay of `5`, neither `T₁ = 0` nor `T₂ = 1`. The feasibility predicate
alone accepts the instance, so `WellFormed` is what rejects it. -/
example : TwoMachineOpenShopTwoDelayValuesFeasible (0, 1, [(1, 1, 5)], 7) ∧
    ¬ WellFormed ((0, 1, [(1, 1, 5)], 7) : TwoMachineFlowShopTwoDelayValuesInstance) ∧
    twoMachineOpenShopTwoDelayValuesDec
      (bitEncode ((0, 1, [(1, 1, 5)], 7) : TwoMachineFlowShopTwoDelayValuesInstance)) =
        false := by
  have hw : ¬ WellFormed ((0, 1, [(1, 1, 5)], 7) : TwoMachineFlowShopTwoDelayValuesInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, fun _ => 6, by decide, by decide, by decide, by decide⟩, hw, ?_⟩
  simp [twoMachineOpenShopTwoDelayValuesDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoMachineOpenShopTwoDelayValuesDec [true] = false := by
  have h : bitDecode (α := TwoMachineFlowShopTwoDelayValuesInstance) [true] = none := rfl
  simp [twoMachineOpenShopTwoDelayValuesDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValues
