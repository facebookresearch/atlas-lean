/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BoundedParallelBatchingMaxLatenessDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingMaxLateness

open BoundedParallelBatchingReleaseCompletion
  (BoundedParallelBatchingReleaseCompletionInstance numJobs proc IsBatchSequence completion
    batchLength)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Batch capacity `1` and two unit jobs due at `1` and `d`; lateness bound `0`. -/
private abbrev twoJobs (d : ℕ) : BoundedParallelBatchingReleaseCompletionInstance :=
  (1, [(1, 1), (1, d)], 0)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : BoundedParallelBatchingReleaseCompletionInstance) :
    boundedParallelBatchingMaxLatenessDec (bitEncode i) = true ↔
      WellFormed i ∧ BoundedParallelBatchingMaxLatenessFeasible i := by
  simp [boundedParallelBatchingMaxLatenessDec, bitDecode_bitEncode]

/-- The second entry of a job's pair is read as its due date here. -/
example : dueDate (twoJobs 7) ⟨1, by decide⟩ = 7 := rfl

/-- A job's processing time is at most the length of its batch. -/
private theorem le_batchLength {n : ℕ} (p : Fin n → ℕ) (B : Fin n → ℕ) (j : Fin n) :
    p j ≤ batchLength p B (B j) :=
  Finset.le_sup (f := p) (by simp)

/-- Job `j` in batch `j`, started at `j`: the jobs complete at `1` and `2`, on time. -/
private theorem twoJobs_two_feasible :
    BoundedParallelBatchingMaxLatenessFeasible (twoJobs 2) := by
  refine ⟨fun j => j.1, fun k => k, by unfold IsBatchSequence; decide, fun k => ?_, by decide⟩
  by_cases hk : k < 2
  · interval_cases k <;> decide
  · rw [Finset.filter_false_of_mem fun j _ => by have hj : j.1 < 2 := j.2; dsimp only; omega]
    simp

/-- Capacity `1` puts the jobs in different batches, one after the other, so one completes at
`2` or later, after its due date `1`. -/
private theorem twoJobs_one_infeasible :
    ¬ BoundedParallelBatchingMaxLatenessFeasible (twoJobs 1) := by
  rintro ⟨B, S, hseq, hcap, hdue⟩
  have hne : B 0 ≠ B 1 := fun h =>
    absurd (Finset.card_le_one.mp (hcap (B 0)) 0 (by simp) 1 (by simp [h])) (by decide)
  have l0 : 1 ≤ batchLength (proc (twoJobs 1)) B (B 0) :=
    le_batchLength (proc (twoJobs 1)) B 0
  have l1 : 1 ≤ batchLength (proc (twoJobs 1)) B (B 1) :=
    le_batchLength (proc (twoJobs 1)) B 1
  have d0 := hdue 0
  have d1 := hdue 1
  unfold completion at d0 d1
  change _ ≤ 1 + 0 at d0
  change _ ≤ 1 + 0 at d1
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := hseq 0 1 h
    omega
  · have := hseq 1 0 h
    omega

/-- One batch of both jobs is allowed once the capacity is `2`: both complete at `1`. -/
example : BoundedParallelBatchingMaxLatenessFeasible (2, [(1, 1), (1, 1)], 0) := by
  refine ⟨fun _ => 0, fun _ => 0, by unfold IsBatchSequence; decide, fun k => ?_, by decide⟩
  by_cases hk : k = 0
  · subst hk; decide
  · rw [Finset.filter_false_of_mem fun j _ => by dsimp only; omega]
    simp

/-- The decision problem accepts the encoding of `twoJobs 2`. -/
example : boundedParallelBatchingMaxLatenessDec (bitEncode (twoJobs 2)) = true := by
  have hw : WellFormed (twoJobs 2) := by unfold WellFormed; decide
  simp [boundedParallelBatchingMaxLatenessDec, bitDecode_bitEncode, hw, twoJobs_two_feasible]

/-- It rejects the encoding of the well-formed instance `twoJobs 1`. -/
example : WellFormed (twoJobs 1) ∧
    boundedParallelBatchingMaxLatenessDec (bitEncode (twoJobs 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [boundedParallelBatchingMaxLatenessDec, bitDecode_bitEncode, twoJobs_one_infeasible]

/-- Malformed: capacity `2` is not below the number of jobs, though the previous example shows
that instance feasible; also capacity `0` and a processing time `0`. Unlike the release-date
parent, the bound `0` is allowed. -/
example :
    ¬ WellFormed ((2, [(1, 1), (1, 1)], 0) : BoundedParallelBatchingReleaseCompletionInstance) ∧
    ¬ WellFormed ((0, [(1, 1), (1, 1)], 0) : BoundedParallelBatchingReleaseCompletionInstance) ∧
    ¬ WellFormed ((1, [(0, 1), (1, 1)], 0) : BoundedParallelBatchingReleaseCompletionInstance) ∧
    WellFormed ((1, [(1, 1), (1, 1)], 0) : BoundedParallelBatchingReleaseCompletionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : boundedParallelBatchingMaxLatenessDec [true] = false := by
  have h : bitDecode (α := BoundedParallelBatchingReleaseCompletionInstance) [true] = none := rfl
  simp [boundedParallelBatchingMaxLatenessDec, h]

end MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingMaxLateness
