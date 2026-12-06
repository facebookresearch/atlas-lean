/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopMeanFlowTimeDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMeanFlowTime

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : FlowShopScheduling.FlowShopSchedulingInstance) :
    twoProcessorFlowShopMeanFlowTimeDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorFlowShopMeanFlowTimeFeasible i := by
  simp [twoProcessorFlowShopMeanFlowTimeDec, bitDecode_bitEncode]

/-- `n` jobs of two unit tasks on two processors, flow-time bound `K`. -/
private abbrev unit (n K : ℕ) : FlowShopScheduling.FlowShopSchedulingInstance :=
  (2, List.replicate n [1, 1], K)

/-- One job runs on `[0, 1)` and `[1, 2)` and completes at `2`. -/
private theorem one_two : TwoProcessorFlowShopMeanFlowTimeFeasible (unit 1 2) :=
  ⟨fun p _ => p.1, by unfold Function.Injective; decide, by decide, by decide, by decide⟩

/-- Two jobs back to back complete on processor `1` at `2` and `3`: total `5`. -/
private theorem two_five : TwoProcessorFlowShopMeanFlowTimeFeasible (unit 2 5) :=
  ⟨fun p j => j.1 + p.1, by unfold Function.Injective; decide, by decide, by decide, by decide⟩

/-- Both jobs complete on processor `1` at `2` or later and at different times, so the total is
at least `5`. -/
private theorem two_four : ¬ TwoProcessorFlowShopMeanFlowTimeFeasible (unit 2 4) := by
  rintro ⟨σ, -, hdisj, hord, hK⟩
  have o0 := hord ⟨0, by decide⟩ (by decide) ⟨0, by decide⟩
  have o1 := hord ⟨0, by decide⟩ (by decide) ⟨1, by decide⟩
  have d := hdisj ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have s := hK ⟨1, by decide⟩ rfl
  change σ ⟨0, by decide⟩ ⟨0, by decide⟩ + 1 ≤ σ ⟨1, by decide⟩ ⟨0, by decide⟩ at o0
  change σ ⟨0, by decide⟩ ⟨1, by decide⟩ + 1 ≤ σ ⟨1, by decide⟩ ⟨1, by decide⟩ at o1
  change σ _ _ + 1 ≤ σ _ _ ∨ σ _ _ + 1 ≤ σ _ _ at d
  change ∑ j : Fin 2, (σ ⟨1, by decide⟩ j + 1) ≤ 4 at s
  rw [Fin.sum_univ_two] at s
  change σ ⟨1, by decide⟩ ⟨0, by decide⟩ + 1 + (σ ⟨1, by decide⟩ ⟨1, by decide⟩ + 1) ≤ 4 at s
  omega

/-- The decision problem accepts `unit 1 2` and `unit 2 5`. -/
example : twoProcessorFlowShopMeanFlowTimeDec (bitEncode (unit 1 2)) = true ∧
    twoProcessorFlowShopMeanFlowTimeDec (bitEncode (unit 2 5)) = true := by
  have hw : WellFormed (unit 1 2) := by unfold WellFormed FlowShopScheduling.WellFormed; decide
  have hw' : WellFormed (unit 2 5) := by unfold WellFormed FlowShopScheduling.WellFormed; decide
  exact ⟨by simp [twoProcessorFlowShopMeanFlowTimeDec, bitDecode_bitEncode, hw, one_two],
    by simp [twoProcessorFlowShopMeanFlowTimeDec, bitDecode_bitEncode, hw', two_five]⟩

/-- It rejects the encoding of the well-formed instance `unit 2 4`. -/
example : WellFormed (unit 2 4) ∧
    twoProcessorFlowShopMeanFlowTimeDec (bitEncode (unit 2 4)) = false := by
  refine ⟨by unfold WellFormed FlowShopScheduling.WellFormed; decide, ?_⟩
  simp [twoProcessorFlowShopMeanFlowTimeDec, bitDecode_bitEncode, two_four]

/-- Malformed: one processor, though the one-task job completes at `1`. -/
example : TwoProcessorFlowShopMeanFlowTimeFeasible ((1, [[1]], 1) :
      FlowShopScheduling.FlowShopSchedulingInstance) ∧
    ¬ WellFormed ((1, [[1]], 1) : FlowShopScheduling.FlowShopSchedulingInstance) :=
  ⟨⟨fun _ _ => 0, by unfold Function.Injective; decide, by decide, by decide, by decide⟩,
    by unfold WellFormed FlowShopScheduling.WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorFlowShopMeanFlowTimeDec [true] = false := by
  have h : bitDecode (α := FlowShopScheduling.FlowShopSchedulingInstance) [true] = none := rfl
  simp [twoProcessorFlowShopMeanFlowTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMeanFlowTime
