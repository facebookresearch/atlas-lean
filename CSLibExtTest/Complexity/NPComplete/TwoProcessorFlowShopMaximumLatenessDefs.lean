/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLatenessDefs

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLateness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two jobs with unit times on both machines and due date `2`; bound `y`. -/
private abbrev twoJobs (y : ℕ × ℕ) : TwoProcessorFlowShopMaximumLatenessInstance :=
  ([(1, 1, 2), (1, 1, 2)], y)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : TwoProcessorFlowShopMaximumLatenessInstance) :
    twoProcessorFlowShopMaximumLatenessDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorFlowShopMaximumLatenessFeasible i := by
  simp [twoProcessorFlowShopMaximumLatenessDec, bitDecode_bitEncode]

/-- Job `j` runs on `M₁` at time `j` and on `M₂` at time `j + 1`: job `1` finishes at `3`, one
unit late. -/
private theorem twoJobs_one_feasible :
    TwoProcessorFlowShopMaximumLatenessFeasible (twoJobs (1, 0)) :=
  ⟨fun j => j.1, fun j => j.1 + 1, by decide, by decide, by decide, by decide⟩

/-- Both jobs start on `M₂` at time `1` or later and cannot share it, so one finishes at time `3`
or later, after its due date. -/
private theorem twoJobs_zero_infeasible :
    ¬ TwoProcessorFlowShopMaximumLatenessFeasible (twoJobs (0, 0)) := by
  rintro ⟨s₁, s₂, -, h₂, hflow, hlate⟩
  have h := h₂ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have f0 := hflow ⟨0, by decide⟩
  have f1 := hflow ⟨1, by decide⟩
  have l0 := hlate ⟨0, by decide⟩
  have l1 := hlate ⟨1, by decide⟩
  change s₂ _ + 1 ≤ s₂ _ ∨ s₂ _ + 1 ≤ s₂ _ at h
  change s₁ _ + 1 ≤ s₂ _ at f0
  change s₁ _ + 1 ≤ s₂ _ at f1
  change s₂ _ + 1 + 0 ≤ 2 + 0 at l0
  change s₂ _ + 1 + 0 ≤ 2 + 0 at l1
  omega

/-- A negative bound `y = 0 - 1` asks the single job to finish one unit before its due date. -/
example : TwoProcessorFlowShopMaximumLatenessFeasible ([(1, 1, 3)], (0, 1)) ∧
    ¬ TwoProcessorFlowShopMaximumLatenessFeasible ([(1, 1, 2)], (0, 1)) := by
  refine ⟨⟨fun _ => 0, fun _ => 1, by decide, by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨s₁, s₂, -, -, hflow, hlate⟩
  have f := hflow ⟨0, by decide⟩
  have l := hlate ⟨0, by decide⟩
  change s₁ _ + 1 ≤ s₂ _ at f
  change s₂ _ + 1 + 1 ≤ 2 + 0 at l
  omega

/-- The decision problem accepts the encoding of `twoJobs (1, 0)`. -/
example : twoProcessorFlowShopMaximumLatenessDec (bitEncode (twoJobs (1, 0))) = true := by
  simp [twoProcessorFlowShopMaximumLatenessDec, bitDecode_bitEncode, WellFormed,
    twoJobs_one_feasible]

/-- It rejects the encoding of the instance `twoJobs (0, 0)`. -/
example : twoProcessorFlowShopMaximumLatenessDec (bitEncode (twoJobs (0, 0))) = false := by
  simp [twoProcessorFlowShopMaximumLatenessDec, bitDecode_bitEncode, twoJobs_zero_infeasible]

/-- There are no malformed instances: `WellFormed` holds for every instance, the empty one
included, so only feasibility decides an encoding. -/
example (i : TwoProcessorFlowShopMaximumLatenessInstance) : WellFormed i := trivial

/-- The empty instance is feasible for any bound. -/
example : twoProcessorFlowShopMaximumLatenessDec
    (bitEncode (([], (0, 5)) : TwoProcessorFlowShopMaximumLatenessInstance)) = true := by
  have hf : TwoProcessorFlowShopMaximumLatenessFeasible ([], (0, 5)) :=
    ⟨fun _ => 0, fun _ => 0, by decide, by decide, by decide, by decide⟩
  simp [twoProcessorFlowShopMaximumLatenessDec, bitDecode_bitEncode, WellFormed, hf]

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorFlowShopMaximumLatenessDec [true] = false := by
  have h : bitDecode (α := TwoProcessorFlowShopMaximumLatenessInstance) [true] = none := rfl
  simp [twoProcessorFlowShopMaximumLatenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMaximumLateness
