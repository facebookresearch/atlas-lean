/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SerialBatchingReleaseCompletionDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingReleaseCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : SerialBatchingReleaseCompletionInstance) :
    serialBatchingReleaseCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ SerialBatchingReleaseCompletionFeasible i := by
  simp [serialBatchingReleaseCompletionDec, bitDecode_bitEncode]

/-- Set-up time `1`, one job of processing time `1` released at `r`, and the bound `K`. -/
private abbrev oneJob (r K : ℕ) : SerialBatchingReleaseCompletionInstance := (1, [(1, r)], K)

/-- The job's batch starts its set-up at `0` and completes at `2`. -/
private theorem oneJob_two_feasible : SerialBatchingReleaseCompletionFeasible (oneJob 0 2) :=
  ⟨fun _ => 0, fun _ => 0, by unfold IsBatchSchedule batchCompletion proc; decide,
    by unfold release; decide, by unfold completion batchCompletion proc; decide⟩

/-- Every batch completes at least the set-up time plus the processing time `2` after its start,
above the bound `1`. -/
private theorem oneJob_one_infeasible : ¬ SerialBatchingReleaseCompletionFeasible (oneJob 0 1) := by
  rintro ⟨b, S, -, -, hs⟩
  have h1 := (Finset.single_le_sum (f := fun j => completion (oneJob 0 1) b S j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)).trans hs
  have h2 := Finset.single_le_sum (f := fun j => proc (oneJob 0 1) j)
    (fun _ _ => Nat.zero_le _)
    (show (0 : Fin (numJobs (oneJob 0 1))) ∈ Finset.univ.filter (fun j => b j = b 0) by simp)
  change S (b 0) + 1 + ∑ j ∈ Finset.univ.filter (fun j => b j = b 0), proc (oneJob 0 1) j ≤ 1
    at h1
  change 1 ≤ ∑ j ∈ Finset.univ.filter (fun j => b j = b 0), proc (oneJob 0 1) j at h2
  omega

/-- The decision problem accepts the encoding of `oneJob 0 2`. -/
example : serialBatchingReleaseCompletionDec (bitEncode (oneJob 0 2)) = true := by
  have hw : WellFormed (oneJob 0 2) := by unfold WellFormed; decide
  simp [serialBatchingReleaseCompletionDec, bitDecode_bitEncode, hw, oneJob_two_feasible]

/-- It rejects the encoding of the well-formed instance `oneJob 0 1`. -/
example : WellFormed (oneJob 0 1) ∧
    serialBatchingReleaseCompletionDec (bitEncode (oneJob 0 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [serialBatchingReleaseCompletionDec, bitDecode_bitEncode, oneJob_one_infeasible]

/-- Released at `3`, the job's batch starts its set-up at `2` and completes at `4`. -/
example : SerialBatchingReleaseCompletionFeasible (oneJob 3 4) :=
  ⟨fun _ => 0, fun _ => 2, by unfold IsBatchSchedule batchCompletion proc; decide,
    by unfold release; decide, by unfold completion batchCompletion proc; decide⟩

/-- Starting the set-up at `1` would start processing at `2`, before the release date `3`. -/
example : ¬ ∀ j, release (oneJob 3 4) j ≤ (fun _ => 1 : ℕ → ℕ) ((fun _ => 0) j) + 1 := by
  unfold release; decide

/-- Two unit jobs in batches `0` and `1`: batch `1` may start only after batch `0` completes
at `2`. -/
example : IsBatchSchedule (1, [(1, 0), (1, 0)], 9) ![0, 1] (fun k => 2 * k) ∧
    ¬ IsBatchSchedule (1, [(1, 0), (1, 0)], 9) ![0, 1] (fun _ => 0) := by
  unfold IsBatchSchedule batchCompletion proc; decide

/-- Jobs of one batch complete together, at the end of the batch. -/
example : completion (1, [(1, 0), (2, 0)], 9) ![0, 0] (fun _ => 0) 0 = 4 := by
  unfold completion batchCompletion proc; decide

/-- Malformed: set-up time `0`. The feasibility predicate alone accepts the bound `1`. -/
example : SerialBatchingReleaseCompletionFeasible (0, [(1, 0)], 1) ∧
    ¬ WellFormed ((0, [(1, 0)], 1) : SerialBatchingReleaseCompletionInstance) ∧
    serialBatchingReleaseCompletionDec
      (bitEncode ((0, [(1, 0)], 1) : SerialBatchingReleaseCompletionInstance)) = false := by
  have hw : ¬ WellFormed ((0, [(1, 0)], 1) : SerialBatchingReleaseCompletionInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, fun _ => 0, by unfold IsBatchSchedule batchCompletion proc; decide,
    by unfold release; decide, by unfold completion batchCompletion proc; decide⟩, hw, ?_⟩
  simp [serialBatchingReleaseCompletionDec, bitDecode_bitEncode, hw]

/-- Malformed: processing time `0`. -/
example : ¬ WellFormed ((1, [(0, 0)], 1) : SerialBatchingReleaseCompletionInstance) := by
  unfold WellFormed; decide

/-- Malformed: the bound `0`. -/
example : ¬ WellFormed ((1, [(1, 0)], 0) : SerialBatchingReleaseCompletionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : serialBatchingReleaseCompletionDec [true] = false := by
  have h : bitDecode (α := SerialBatchingReleaseCompletionInstance) [true] = none := rfl
  simp [serialBatchingReleaseCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingReleaseCompletion
