/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMaximumLatenessDefs

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMaximumLateness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two jobs with unit times on both machines and due date `2`; bound `y`. -/
private abbrev twoJobs (y : ℕ × ℕ) : TwoProcessorNoWaitFlowShopMaximumLatenessInstance :=
  ([(1, 1, 2), (1, 1, 2)], y)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : TwoProcessorNoWaitFlowShopMaximumLatenessInstance) :
    twoProcessorNoWaitFlowShopMaximumLatenessDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorNoWaitFlowShopMaximumLatenessFeasible i := by
  simp [twoProcessorNoWaitFlowShopMaximumLatenessDec, bitDecode_bitEncode]

/-- Job `j` runs on `M₁` at time `j` and on `M₂` right after, at time `j + 1`: job `1` finishes
at `3`, one unit late. -/
private theorem twoJobs_one_feasible :
    TwoProcessorNoWaitFlowShopMaximumLatenessFeasible (twoJobs (1, 0)) :=
  ⟨fun j => j.1, fun j => j.1 + 1, by decide, by decide, by decide, by decide⟩

/-- Both jobs start on `M₂` at time `1` or later and cannot share it, so one finishes at time `3`
or later, after its due date. -/
private theorem twoJobs_zero_infeasible :
    ¬ TwoProcessorNoWaitFlowShopMaximumLatenessFeasible (twoJobs (0, 0)) := by
  rintro ⟨s₁, s₂, -, h₂, hflow, hlate⟩
  have h := h₂ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have f0 := hflow ⟨0, by decide⟩
  have f1 := hflow ⟨1, by decide⟩
  have l0 := hlate ⟨0, by decide⟩
  have l1 := hlate ⟨1, by decide⟩
  change s₂ _ + 1 ≤ s₂ _ ∨ s₂ _ + 1 ≤ s₂ _ at h
  change s₂ _ = s₁ _ + 1 at f0
  change s₂ _ = s₁ _ + 1 at f1
  change s₂ _ + 1 + 0 ≤ 2 + 0 at l0
  change s₂ _ + 1 + 0 ≤ 2 + 0 at l1
  omega

/-- A negative bound `y = 0 - 1` asks the single job to finish one unit before its due date. -/
example : TwoProcessorNoWaitFlowShopMaximumLatenessFeasible ([(1, 1, 3)], (0, 1)) ∧
    ¬ TwoProcessorNoWaitFlowShopMaximumLatenessFeasible ([(1, 1, 2)], (0, 1)) := by
  refine ⟨⟨fun _ => 0, fun _ => 1, by decide, by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨s₁, s₂, -, -, hflow, hlate⟩
  have f := hflow ⟨0, by decide⟩
  have l := hlate ⟨0, by decide⟩
  change s₂ _ = s₁ _ + 1 at f
  change s₂ _ + 1 + 1 ≤ 2 + 0 at l
  omega

/-- No waiting: a job of lengths `2` and `1` started at time `0` on `M₁` must start on `M₂` at
exactly `2`, so a schedule that waits until time `3` is not one, even though it would satisfy the
flow-shop order. -/
example : ¬ ∀ j : Job ([(2, 1, 5)], (0, 0)),
    (fun _ => 3 : Job ([(2, 1, 5)], (0, 0)) → ℕ) j =
      (fun _ => 0 : Job ([(2, 1, 5)], (0, 0)) → ℕ) j + time₁ ([(2, 1, 5)], (0, 0)) j := by
  decide

/-- The decision problem accepts the encoding of `twoJobs (1, 0)`. -/
example : twoProcessorNoWaitFlowShopMaximumLatenessDec (bitEncode (twoJobs (1, 0))) = true := by
  simp [twoProcessorNoWaitFlowShopMaximumLatenessDec, bitDecode_bitEncode, WellFormed,
    twoJobs_one_feasible]

/-- It rejects the encoding of the instance `twoJobs (0, 0)`. -/
example : twoProcessorNoWaitFlowShopMaximumLatenessDec (bitEncode (twoJobs (0, 0))) = false := by
  simp [twoProcessorNoWaitFlowShopMaximumLatenessDec, bitDecode_bitEncode, twoJobs_zero_infeasible]

/-- There are no malformed instances: `WellFormed` holds for every instance, the empty one
included, so only feasibility decides an encoding. -/
example (i : TwoProcessorNoWaitFlowShopMaximumLatenessInstance) : WellFormed i := trivial

/-- The empty instance is feasible for any bound. -/
example : twoProcessorNoWaitFlowShopMaximumLatenessDec
    (bitEncode (([], (0, 5)) : TwoProcessorNoWaitFlowShopMaximumLatenessInstance)) = true := by
  have hf : TwoProcessorNoWaitFlowShopMaximumLatenessFeasible ([], (0, 5)) :=
    ⟨fun _ => 0, fun _ => 0, by decide, by decide, by decide, by decide⟩
  simp [twoProcessorNoWaitFlowShopMaximumLatenessDec, bitDecode_bitEncode, WellFormed, hf]

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorNoWaitFlowShopMaximumLatenessDec [true] = false := by
  have h : bitDecode (α := TwoProcessorNoWaitFlowShopMaximumLatenessInstance) [true] = none := rfl
  simp [twoProcessorNoWaitFlowShopMaximumLatenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMaximumLateness
