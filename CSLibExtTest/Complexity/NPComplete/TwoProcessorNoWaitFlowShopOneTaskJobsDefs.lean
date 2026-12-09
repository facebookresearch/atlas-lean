/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobsDefs

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- A two-task job with unit tasks and a one-task job with a unit task on the second processor;
deadline `D`. -/
private abbrev twoJobs (D : ℕ) : TwoProcessorNoWaitFlowShopOneTaskJobsInstance :=
  ([(true, 1, 1), (false, 0, 1)], D)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : TwoProcessorNoWaitFlowShopOneTaskJobsInstance) :
    twoProcessorNoWaitFlowShopOneTaskJobsDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorNoWaitFlowShopOneTaskJobsFeasible i := by
  simp [twoProcessorNoWaitFlowShopOneTaskJobsDec, bitDecode_bitEncode]

/-- Only the first job has a first task. -/
example : HasFirstTask (twoJobs 2) ⟨0, by decide⟩ ∧ ¬ HasFirstTask (twoJobs 2) ⟨1, by decide⟩ := by
  unfold HasFirstTask; decide

/-- The one-task job runs on the second processor at time `0`; the two-task job runs its first
task at time `0` and its second, without waiting, at time `1`. -/
private theorem twoJobs_two_feasible :
    TwoProcessorNoWaitFlowShopOneTaskJobsFeasible (twoJobs 2) :=
  ⟨fun _ => 0, fun j => 1 - j.1, by unfold HasFirstTask; decide, by unfold HasFirstTask; decide,
    by decide, by decide, by decide, by unfold HasFirstTask; decide⟩

/-- With deadline `1` the two-task job cannot run both of its tasks. -/
private theorem twoJobs_one_infeasible :
    ¬ TwoProcessorNoWaitFlowShopOneTaskJobsFeasible (twoJobs 1) := by
  rintro ⟨σ₁, σ₂, -, -, -, -, hD, hnw⟩
  have n := hnw ⟨0, by decide⟩ (by unfold HasFirstTask; decide)
  have d := hD ⟨0, by decide⟩
  change σ₂ _ = σ₁ _ + 1 at n
  change σ₂ _ + 1 ≤ 1 at d
  omega

/-- Two one-task jobs share the second processor even with no first tasks: with deadline `1`
both would start at `0`, which a one-processor schedule forbids. -/
example : ¬ TwoProcessorNoWaitFlowShopOneTaskJobsFeasible ([(false, 0, 1), (false, 0, 1)], 1) := by
  rintro ⟨σ₁, σ₂, -, -, hinj, -, hD, -⟩
  have a := hD ⟨0, by decide⟩
  have b := hD ⟨1, by decide⟩
  change σ₂ _ + 1 ≤ 1 at a
  change σ₂ _ + 1 ≤ 1 at b
  exact absurd (hinj (a₁ := ⟨0, by decide⟩) (a₂ := ⟨1, by decide⟩) (by omega)) (by decide)

/-- The decision problem accepts the encoding of `twoJobs 2`. -/
example : twoProcessorNoWaitFlowShopOneTaskJobsDec (bitEncode (twoJobs 2)) = true := by
  have hw : WellFormed (twoJobs 2) := by unfold WellFormed; decide
  simp [twoProcessorNoWaitFlowShopOneTaskJobsDec, bitDecode_bitEncode, hw, twoJobs_two_feasible]

/-- It rejects the encoding of the well-formed instance `twoJobs 1`. -/
example : WellFormed (twoJobs 1) ∧
    twoProcessorNoWaitFlowShopOneTaskJobsDec (bitEncode (twoJobs 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [twoProcessorNoWaitFlowShopOneTaskJobsDec, bitDecode_bitEncode, twoJobs_one_infeasible]

/-- Malformed but feasible: a one-task job recording a first length `5`, which no condition
reads; the decision problem rejects it only through `WellFormed`. -/
example : TwoProcessorNoWaitFlowShopOneTaskJobsFeasible ([(false, 5, 1)], 1) ∧
    twoProcessorNoWaitFlowShopOneTaskJobsDec
      (bitEncode (([(false, 5, 1)], 1) : TwoProcessorNoWaitFlowShopOneTaskJobsInstance)) =
        false := by
  have hw : ¬ WellFormed (([(false, 5, 1)], 1) : TwoProcessorNoWaitFlowShopOneTaskJobsInstance) :=
    by unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, fun _ => 0, by unfold HasFirstTask; decide,
    by unfold HasFirstTask; decide, by decide, by decide, by decide,
    by unfold HasFirstTask; decide⟩, ?_⟩
  simp [twoProcessorNoWaitFlowShopOneTaskJobsDec, bitDecode_bitEncode, hw]

/-- Malformed: deadline `0`. -/
example : ¬ WellFormed (([], 0) : TwoProcessorNoWaitFlowShopOneTaskJobsInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorNoWaitFlowShopOneTaskJobsDec [true] = false := by
  have h : bitDecode (α := TwoProcessorNoWaitFlowShopOneTaskJobsInstance) [true] = none := rfl
  simp [twoProcessorNoWaitFlowShopOneTaskJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobs
