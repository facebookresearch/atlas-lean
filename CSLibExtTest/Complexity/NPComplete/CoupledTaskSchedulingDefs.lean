/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CoupledTaskSchedulingDefs

namespace MetaMathlibExt.Complexity.NPComplete.CoupledTaskScheduling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two coupled jobs, each a unit operation, an exact delay `1` and a unit operation; makespan
bound `K`. -/
private abbrev twoJobs (K : ℕ) : CoupledTaskSchedulingInstance := ([(1, 1, 1), (1, 1, 1)], K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : CoupledTaskSchedulingInstance) :
    coupledTaskSchedulingDec (bitEncode i) = true ↔
      WellFormed i ∧ CoupledTaskSchedulingFeasible i := by
  simp [coupledTaskSchedulingDec, bitDecode_bitEncode]

/-- The second operation starts exactly `L` after the first ends: job `(2, 3, 1)` started at `5`
occupies `[5, 7)` and `[10, 11)`. -/
example : operations (2, 3, 1) 5 = [(5, 7), (10, 11)] := rfl

/-- The jobs interleave: job `1` starts in job `0`'s delay, and both end by time `4`. -/
private theorem twoJobs_four_feasible : CoupledTaskSchedulingFeasible (twoJobs 4) :=
  ⟨fun j => j.1, by decide, by decide⟩

/-- Makespan `3` forces both jobs to start at `0`, so their first operations overlap. -/
private theorem twoJobs_three_infeasible : ¬ CoupledTaskSchedulingFeasible (twoJobs 3) := by
  rintro ⟨s, hK, hdis⟩
  have k0 := hK 0
  have k1 := hK 1
  change s 0 + 1 + 1 + 1 ≤ 3 at k0
  change s 1 + 1 + 1 + 1 ≤ 3 at k1
  have h := hdis 0 1 (by decide) (s 0, s 0 + 1) (by simp [operations]) (s 1, s 1 + 1)
    (by simp [operations])
  dsimp only at h
  omega

/-- The two operations of one job need no separation from each other: with delay `0` they are
adjacent. -/
example : CoupledTaskSchedulingFeasible ([(1, 0, 1)], 2) :=
  ⟨fun _ => 0, by decide, by decide⟩

/-- The decision problem accepts the encoding of `twoJobs 4`. -/
example : coupledTaskSchedulingDec (bitEncode (twoJobs 4)) = true := by
  have hw : WellFormed (twoJobs 4) := by unfold WellFormed; decide
  simp [coupledTaskSchedulingDec, bitDecode_bitEncode, hw, twoJobs_four_feasible]

/-- It rejects the encoding of the well-formed instance `twoJobs 3`. -/
example : WellFormed (twoJobs 3) ∧ coupledTaskSchedulingDec (bitEncode (twoJobs 3)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [coupledTaskSchedulingDec, bitDecode_bitEncode, twoJobs_three_infeasible]

/-- Malformed but feasible: a first operation of length `0` still has a schedule, and the
decision problem rejects the instance only through `WellFormed`. -/
example : CoupledTaskSchedulingFeasible ([(0, 0, 1)], 1) ∧
    coupledTaskSchedulingDec (bitEncode (([(0, 0, 1)], 1) : CoupledTaskSchedulingInstance)) =
      false := by
  have hw : ¬ WellFormed (([(0, 0, 1)], 1) : CoupledTaskSchedulingInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, by decide, by decide⟩, ?_⟩
  simp [coupledTaskSchedulingDec, bitDecode_bitEncode, hw]

/-- Malformed: a second operation of length `0`. -/
example : ¬ WellFormed (([(1, 0, 0)], 1) : CoupledTaskSchedulingInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : coupledTaskSchedulingDec [true] = false := by
  have h : bitDecode (α := CoupledTaskSchedulingInstance) [true] = none := rfl
  simp [coupledTaskSchedulingDec, h]

end MetaMathlibExt.Complexity.NPComplete.CoupledTaskScheduling
