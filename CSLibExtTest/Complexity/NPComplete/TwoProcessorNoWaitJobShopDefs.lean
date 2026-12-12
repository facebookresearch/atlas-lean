/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopDefs

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShop

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open JobShopScheduling (JobShopSchedulingInstance)

/-- Two processors and two one-task jobs, each a unit task on processor `1`; deadline `D`. -/
private abbrev twoJobs (D : ℕ) : JobShopSchedulingInstance := (2, [[(1, 1)], [(1, 1)]], D)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : JobShopSchedulingInstance) :
    twoProcessorNoWaitJobShopDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorNoWaitJobShopFeasible i := by
  simp [twoProcessorNoWaitJobShopDec, bitDecode_bitEncode]

/-- Job `j` starts at time `j`, so both jobs finish by time `2`. -/
private theorem twoJobs_two_feasible : TwoProcessorNoWaitJobShopFeasible (twoJobs 2) :=
  ⟨fun t => t.1.1, by decide, by decide, by decide, by decide, by decide⟩

/-- Both tasks would have to start at time `0` on processor `1`, which a one-processor schedule
forbids. -/
private theorem twoJobs_one_infeasible : ¬ TwoProcessorNoWaitJobShopFeasible (twoJobs 1) := by
  rintro ⟨σ, hinj, -, -, hd, -⟩
  have a := hd ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have b := hd ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  change σ _ + 1 ≤ 1 at a
  change σ _ + 1 ≤ 1 at b
  exact absurd (hinj ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ rfl
    (by omega)) (by decide)

/-- The decision problem accepts the encoding of `twoJobs 2`. -/
example : twoProcessorNoWaitJobShopDec (bitEncode (twoJobs 2)) = true := by
  have hw : WellFormed (twoJobs 2) := by
    unfold WellFormed JobShopScheduling.WellFormed; decide
  simp [twoProcessorNoWaitJobShopDec, bitDecode_bitEncode, hw, twoJobs_two_feasible]

/-- It rejects the encoding of the well-formed instance `twoJobs 1`. -/
example : WellFormed (twoJobs 1) ∧
    twoProcessorNoWaitJobShopDec (bitEncode (twoJobs 1)) = false := by
  refine ⟨by unfold WellFormed JobShopScheduling.WellFormed; decide, ?_⟩
  simp [twoProcessorNoWaitJobShopDec, bitDecode_bitEncode, twoJobs_one_infeasible]

/-- No waiting: starting the second unit task of a job one unit after the first ends keeps the
job order but breaks the no-wait condition. -/
example :
    let i : JobShopSchedulingInstance := (2, [[(1, 1), (1, 2)]], 3)
    let t₀ : JobShopScheduling.Task i := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
    let t₁ : JobShopScheduling.Task i := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
    let σ : JobShopScheduling.Task i → ℕ := fun t => 2 * t.2.1
    σ t₀ + JobShopScheduling.taskLength i t₀ ≤ σ t₁ ∧
      σ t₁ ≠ σ t₀ + JobShopScheduling.taskLength i t₀ := by
  decide

/-- Malformed but feasible: three processors and one unit task on processor `3`; the decision
problem rejects it only through `WellFormed`. -/
example : TwoProcessorNoWaitJobShopFeasible (3, [[(1, 3)]], 1) ∧
    twoProcessorNoWaitJobShopDec
      (bitEncode ((3, [[(1, 3)]], 1) : JobShopSchedulingInstance)) = false := by
  have hw : ¬ WellFormed (3, [[(1, 3)]], 1) := by
    unfold WellFormed JobShopScheduling.WellFormed; decide
  refine ⟨⟨fun _ => 0, by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  simp [twoProcessorNoWaitJobShopDec, bitDecode_bitEncode, hw]

/-- Malformed: a parent clause fails (two consecutive tasks of a job on one processor). -/
example : ¬ WellFormed (2, [[(1, 1), (1, 1)]], 5) := by
  unfold WellFormed JobShopScheduling.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorNoWaitJobShopDec [true] = false := by
  have h : bitDecode (α := JobShopSchedulingInstance) [true] = none := rfl
  simp [twoProcessorNoWaitJobShopDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShop
