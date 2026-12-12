/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobsDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobs

open SerialBatchingWeightedCompletion
  (SerialBatchingWeightedCompletionInstance numJobs IsBatchSchedule completion weight)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : SerialBatchingWeightedLateJobsInstance) :
    serialBatchingWeightedLateJobsDec (bitEncode i) = true ↔
      WellFormed i ∧ SerialBatchingWeightedLateJobsFeasible i := by
  simp [serialBatchingWeightedLateJobsDec, bitDecode_bitEncode]

/-- Set-up time `1`, one job of processing time `1` and weight `3`, the bound `K` and the due
dates `ds`. -/
private abbrev oneJob (K : ℕ) (ds : List ℕ) : SerialBatchingWeightedLateJobsInstance :=
  ((1, [(1, 3)], K), ds)

/-- The job's batch completes at `2`, its due date, so it is not late. -/
private theorem oneJob_on_time_feasible : SerialBatchingWeightedLateJobsFeasible (oneJob 0 [2]) :=
  ⟨fun _ => 0, fun _ => 0,
    by unfold IsBatchSchedule SerialBatchingWeightedCompletion.batchCompletion
        SerialBatchingWeightedCompletion.proc; decide,
    by unfold dueDate completion SerialBatchingWeightedCompletion.batchCompletion
        SerialBatchingWeightedCompletion.proc weight; decide⟩

/-- Every batch completes at `2` or later, after the due date `1`, so the weight `3` exceeds
the bound `2`. -/
private theorem oneJob_late_infeasible :
    ¬ SerialBatchingWeightedLateJobsFeasible (oneJob 2 [1]) := by
  rintro ⟨b, S, -, hs⟩
  have h2 := Finset.single_le_sum (f := fun j => SerialBatchingWeightedCompletion.proc
      (oneJob 2 [1]).1 j) (fun _ _ => Nat.zero_le _)
    (show (0 : Fin (numJobs (oneJob 2 [1]).1)) ∈ Finset.univ.filter (fun j => b j = b 0) by simp)
  change 1 ≤ ∑ j ∈ Finset.univ.filter (fun j => b j = b 0),
    SerialBatchingWeightedCompletion.proc (oneJob 2 [1]).1 j at h2
  have hmem : 0 ∈ Finset.univ.filter
      (fun j => dueDate (oneJob 2 [1]) j < completion (oneJob 2 [1]).1 b S j) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change 1 < S (b 0) + 1 + ∑ j ∈ Finset.univ.filter (fun j => b j = b 0),
      SerialBatchingWeightedCompletion.proc (oneJob 2 [1]).1 j
    omega
  have hj := (Finset.single_le_sum (f := fun j => weight (oneJob 2 [1]).1 j)
    (fun _ _ => Nat.zero_le _) hmem).trans hs
  change 3 ≤ 2 at hj
  omega

/-- The decision problem accepts the encoding of `oneJob 0 [2]`. -/
example : serialBatchingWeightedLateJobsDec (bitEncode (oneJob 0 [2])) = true := by
  have hw : WellFormed (oneJob 0 [2]) := by
    unfold WellFormed SerialBatchingWeightedCompletion.WellFormed; decide
  simp [serialBatchingWeightedLateJobsDec, bitDecode_bitEncode, hw, oneJob_on_time_feasible]

/-- It rejects the encoding of the well-formed instance `oneJob 2 [1]`. -/
example : WellFormed (oneJob 2 [1]) ∧
    serialBatchingWeightedLateJobsDec (bitEncode (oneJob 2 [1])) = false := by
  refine ⟨by unfold WellFormed SerialBatchingWeightedCompletion.WellFormed; decide, ?_⟩
  simp [serialBatchingWeightedLateJobsDec, bitDecode_bitEncode, oneJob_late_infeasible]

/-- Malformed: two due dates for one job. The feasibility predicate reads only the first and
accepts the instance. -/
example : SerialBatchingWeightedLateJobsFeasible (oneJob 0 [2, 7]) ∧
    ¬ WellFormed (oneJob 0 [2, 7]) ∧
    serialBatchingWeightedLateJobsDec (bitEncode (oneJob 0 [2, 7])) = false := by
  have hw : ¬ WellFormed (oneJob 0 [2, 7]) := by
    unfold WellFormed SerialBatchingWeightedCompletion.WellFormed; decide
  refine ⟨⟨fun _ => 0, fun _ => 0,
    by unfold IsBatchSchedule SerialBatchingWeightedCompletion.batchCompletion
        SerialBatchingWeightedCompletion.proc; decide,
    by unfold dueDate completion SerialBatchingWeightedCompletion.batchCompletion
        SerialBatchingWeightedCompletion.proc weight; decide⟩, hw, ?_⟩
  simp [serialBatchingWeightedLateJobsDec, bitDecode_bitEncode, hw]

/-- Malformed: no due date; `dueDate` then reads `0` (`getD`). -/
example : ¬ WellFormed (oneJob 0 []) ∧ dueDate (oneJob 0 []) 0 = 0 := by
  unfold WellFormed SerialBatchingWeightedCompletion.WellFormed dueDate; decide

/-- Malformed: set-up time `0`. -/
example : ¬ WellFormed (((0, [(1, 3)], 0), [2]) : SerialBatchingWeightedLateJobsInstance) := by
  unfold WellFormed SerialBatchingWeightedCompletion.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : serialBatchingWeightedLateJobsDec [true] = false := by
  have h : bitDecode (α := SerialBatchingWeightedLateJobsInstance) [true] = none := rfl
  simp [serialBatchingWeightedLateJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobs
