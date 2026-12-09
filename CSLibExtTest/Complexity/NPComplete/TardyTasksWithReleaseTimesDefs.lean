/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TardyTasksWithReleaseTimesDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.TardyTasksWithReleaseTimes

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : TardyTasksWithReleaseTimesInstance) :
    tardyTasksWithReleaseTimesDec (bitEncode i) = true ↔
      WellFormed i ∧ TardyTasksWithReleaseTimesFeasible i := by
  simp [tardyTasksWithReleaseTimesDec, bitDecode_bitEncode]

/-- Two unit tasks released at `0` with deadlines `1` and `2`; at most one tardy task. -/
private abbrev onTime : TardyTasksWithReleaseTimesInstance := ([(1, 0, 1), (1, 0, 2)], 1)

/-- Two unit tasks released at `2` with deadline `1`; at most one tardy task. -/
private abbrev late : TardyTasksWithReleaseTimesInstance := ([(1, 2, 1), (1, 2, 1)], 1)

/-- Starting the tasks at `0` and `1` meets both deadlines. -/
private theorem onTime_feasible : TardyTasksWithReleaseTimesFeasible onTime :=
  ⟨fun t => t, by unfold IsOneProcessorSchedule; decide, by decide, by decide⟩

/-- Neither task can start before its release time `2`, so both miss deadline `1`. -/
private theorem late_infeasible : ¬ TardyTasksWithReleaseTimesFeasible late := by
  rintro ⟨σ, -, hrel, hcard⟩
  rw [Finset.filter_true_of_mem fun t _ => by
    have hr : releaseTime late t = 2 := by fin_cases t <;> rfl
    have hd : deadline late t = 1 := by fin_cases t <;> rfl
    have hl : taskLength late t = 1 := by fin_cases t <;> rfl
    have := hrel t
    omega] at hcard
  exact absurd hcard (by decide)

/-- The decision problem accepts the encoding of `onTime`. -/
example : tardyTasksWithReleaseTimesDec (bitEncode onTime) = true := by
  have hw : WellFormed onTime := by unfold WellFormed; decide
  simp [tardyTasksWithReleaseTimesDec, bitDecode_bitEncode, hw, onTime_feasible]

/-- It rejects the encoding of the well-formed instance `late`. -/
example : WellFormed late ∧ tardyTasksWithReleaseTimesDec (bitEncode late) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [tardyTasksWithReleaseTimesDec, bitDecode_bitEncode, late_infeasible]

/-- Malformed: bound `K` above the number of tasks. Every schedule then qualifies, so the
feasibility predicate alone accepts `late` with `K = 3`. -/
example : TardyTasksWithReleaseTimesFeasible ([(1, 2, 1), (1, 2, 1)], 3) ∧
    ¬ WellFormed (([(1, 2, 1), (1, 2, 1)], 3) : TardyTasksWithReleaseTimesInstance) ∧
    tardyTasksWithReleaseTimesDec
      (bitEncode (([(1, 2, 1), (1, 2, 1)], 3) : TardyTasksWithReleaseTimesInstance)) = false := by
  have hw : ¬ WellFormed (([(1, 2, 1), (1, 2, 1)], 3) : TardyTasksWithReleaseTimesInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun t => t + 2, by unfold IsOneProcessorSchedule; decide, by decide, by decide⟩, hw, ?_⟩
  simp [tardyTasksWithReleaseTimesDec, bitDecode_bitEncode, hw]

/-- Malformed: a task of length `0`, a deadline `0`, and `K = 0`. -/
example : ¬ WellFormed (([(0, 0, 1)], 1) : TardyTasksWithReleaseTimesInstance) ∧
    ¬ WellFormed (([(1, 0, 0)], 1) : TardyTasksWithReleaseTimesInstance) ∧
    ¬ WellFormed (([(1, 0, 1)], 0) : TardyTasksWithReleaseTimesInstance) := by
  unfold WellFormed; decide

/-- A task finishing exactly at its deadline is on time: start `0`, length `1`, deadline `1`. -/
example : (Finset.univ.filter fun t : Task ([(1, 0, 1)], 1) =>
    deadline ([(1, 0, 1)], 1) t < (fun _ => 0) t + taskLength ([(1, 0, 1)], 1) t).card = 0 := by
  decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : tardyTasksWithReleaseTimesDec [true] = false := by
  have h : bitDecode (α := TardyTasksWithReleaseTimesInstance) [true] = none := rfl
  simp [tardyTasksWithReleaseTimesDec, h]

end MetaMathlibExt.Complexity.NPComplete.TardyTasksWithReleaseTimes
