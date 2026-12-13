/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopMaximumLatenessDefs

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMaximumLateness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open TwoProcessorFlowShopMaximumLateness
  (TwoProcessorFlowShopMaximumLatenessInstance Job time₁ time₂ dueDate WellFormed)

/-- One job with unit operations on both machines and due date `d`; bound `0`. -/
private abbrev oneJob (d : ℕ) : TwoProcessorFlowShopMaximumLatenessInstance :=
  ([(1, 1, d)], (0, 0))

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : TwoProcessorFlowShopMaximumLatenessInstance) :
    twoProcessorOpenShopMaximumLatenessDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorOpenShopMaximumLatenessFeasible i := by
  simp [twoProcessorOpenShopMaximumLatenessDec, bitDecode_bitEncode]

/-- The job runs on `M₁` at time `0` and on `M₂` at time `1`, finishing by its due date `2`. -/
private theorem oneJob_two_feasible : TwoProcessorOpenShopMaximumLatenessFeasible (oneJob 2) :=
  ⟨fun _ => 0, fun _ => 1, by decide, by decide, by decide, by decide⟩

/-- Open shop: the operations may run in either order, here `M₂` first. -/
example : TwoProcessorOpenShopMaximumLatenessFeasible (oneJob 2) :=
  ⟨fun _ => 1, fun _ => 0, by decide, by decide, by decide, by decide⟩

/-- Due date `1` needs both operations of the job at time `0`, which an open shop forbids. -/
private theorem oneJob_one_infeasible :
    ¬ TwoProcessorOpenShopMaximumLatenessFeasible (oneJob 1) := by
  rintro ⟨s₁, s₂, -, -, hsep, hlate⟩
  have h := hsep ⟨0, by decide⟩
  have l := hlate ⟨0, by decide⟩
  change s₁ _ + 1 ≤ s₂ _ ∨ s₂ _ + 1 ≤ s₁ _ at h
  change s₁ _ + 1 + 0 ≤ 1 + 0 ∧ s₂ _ + 1 + 0 ≤ 1 + 0 at l
  omega

/-- Two jobs may use the two machines at the same time: job `0` on `M₁` and job `1` on `M₂`
first, then swapped, both done by time `2`. -/
example : TwoProcessorOpenShopMaximumLatenessFeasible ([(1, 1, 2), (1, 1, 2)], (0, 0)) :=
  ⟨fun j => j.1, fun j => 1 - j.1, by decide, by decide, by decide, by decide⟩

/-- The decision problem accepts the encoding of `oneJob 2`. -/
example : twoProcessorOpenShopMaximumLatenessDec (bitEncode (oneJob 2)) = true := by
  simp [twoProcessorOpenShopMaximumLatenessDec, bitDecode_bitEncode,
    TwoProcessorFlowShopMaximumLateness.WellFormed, oneJob_two_feasible]

/-- It rejects the encoding of the instance `oneJob 1`. -/
example : twoProcessorOpenShopMaximumLatenessDec (bitEncode (oneJob 1)) = false := by
  simp [twoProcessorOpenShopMaximumLatenessDec, bitDecode_bitEncode, oneJob_one_infeasible]

/-- There are no malformed instances: the parent's `WellFormed` holds for every instance, so
only feasibility decides an encoding. -/
example (i : TwoProcessorFlowShopMaximumLatenessInstance) : WellFormed i := trivial

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorOpenShopMaximumLatenessDec [true] = false := by
  have h : bitDecode (α := TwoProcessorFlowShopMaximumLatenessInstance) [true] = none := rfl
  simp [twoProcessorOpenShopMaximumLatenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMaximumLateness
