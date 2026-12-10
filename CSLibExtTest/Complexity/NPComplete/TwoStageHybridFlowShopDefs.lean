/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoStageHybridFlowShopDefs

namespace MetaMathlibExt.Complexity.NPComplete.TwoStageHybridFlowShop

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two jobs with unit times at both stages; makespan bound `K`. -/
private abbrev twoJobs (K : ℕ) : TwoStageHybridFlowShopInstance := ([(1, 1), (1, 1)], K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : TwoStageHybridFlowShopInstance) :
    twoStageHybridFlowShopDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoStageHybridFlowShopFeasible i := by
  simp [twoStageHybridFlowShopDec, bitDecode_bitEncode]

/-- Both jobs run stage 1 at time `0` on the two stage-1 machines, then stage 2 at times `1` and
`2`: makespan `3`. -/
private theorem twoJobs_three_feasible : TwoStageHybridFlowShopFeasible (twoJobs 3) :=
  ⟨fun j => j, fun _ => 0, fun j => j.1 + 1, by decide, by decide, by decide, by decide⟩

/-- Stage 2 has one machine and both jobs reach it at time `1` or later, so one finishes at `3`
or later. -/
private theorem twoJobs_two_infeasible : ¬ TwoStageHybridFlowShopFeasible (twoJobs 2) := by
  rintro ⟨μ, s₁, s₂, -, h₂, hflow, hK⟩
  have h := h₂ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have f0 := hflow ⟨0, by decide⟩
  have f1 := hflow ⟨1, by decide⟩
  have k0 := hK ⟨0, by decide⟩
  have k1 := hK ⟨1, by decide⟩
  change s₂ _ + 1 ≤ s₂ _ ∨ s₂ _ + 1 ≤ s₂ _ at h
  change s₁ _ + 1 ≤ s₂ _ at f0
  change s₁ _ + 1 ≤ s₂ _ at f1
  change s₂ _ + 1 ≤ 2 at k0
  change s₂ _ + 1 ≤ 2 at k1
  omega

/-- Two jobs on the same stage-1 machine may not both start there at time `0`. -/
example : ¬ ∀ j k : Fin 2, j ≠ k → (fun _ => (0 : Fin 2)) j = (fun _ => (0 : Fin 2)) k →
    (fun _ => 0) j + (([(1, 1), (1, 1)] : List (ℕ × ℕ)).get j).1 ≤ (fun _ => 0) k ∨
      (fun _ => 0) k + (([(1, 1), (1, 1)] : List (ℕ × ℕ)).get k).1 ≤ (fun _ => 0) j := by
  decide

/-- The decision problem accepts the encoding of `twoJobs 3`. -/
example : twoStageHybridFlowShopDec (bitEncode (twoJobs 3)) = true := by
  have hw : WellFormed (twoJobs 3) := by unfold WellFormed; decide
  simp [twoStageHybridFlowShopDec, bitDecode_bitEncode, hw, twoJobs_three_feasible]

/-- It rejects the encoding of the well-formed instance `twoJobs 2`. -/
example : WellFormed (twoJobs 2) ∧ twoStageHybridFlowShopDec (bitEncode (twoJobs 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [twoStageHybridFlowShopDec, bitDecode_bitEncode, twoJobs_two_infeasible]

/-- Malformed but feasible: a zero stage-1 time lets the job finish at time `1`, and the decision
problem rejects it only through `WellFormed`. -/
example : TwoStageHybridFlowShopFeasible ([(0, 1)], 1) ∧
    twoStageHybridFlowShopDec (bitEncode (([(0, 1)], 1) : TwoStageHybridFlowShopInstance)) =
      false := by
  have hw : ¬ WellFormed (([(0, 1)], 1) : TwoStageHybridFlowShopInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0, by decide, by decide, by decide, by decide⟩, ?_⟩
  simp [twoStageHybridFlowShopDec, bitDecode_bitEncode, hw]

/-- Malformed: a zero stage-2 time. -/
example : ¬ WellFormed (([(1, 0)], 5) : TwoStageHybridFlowShopInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoStageHybridFlowShopDec [true] = false := by
  have h : bitDecode (α := TwoStageHybridFlowShopInstance) [true] = none := rfl
  simp [twoStageHybridFlowShopDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoStageHybridFlowShop
