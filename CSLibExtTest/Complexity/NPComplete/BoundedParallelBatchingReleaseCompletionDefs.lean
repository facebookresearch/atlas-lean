/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletionDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Batch capacity `1` and two unit jobs released at `0`; bound `K`. -/
private abbrev twoJobs (K : ℕ) : BoundedParallelBatchingReleaseCompletionInstance :=
  (1, [(1, 0), (1, 0)], K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : BoundedParallelBatchingReleaseCompletionInstance) :
    boundedParallelBatchingReleaseCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ BoundedParallelBatchingReleaseCompletionFeasible i := by
  simp [boundedParallelBatchingReleaseCompletionDec, bitDecode_bitEncode]

/-- A batch takes the largest processing time of its jobs, and an empty batch takes `0`. -/
example : batchLength ![1, 3] (fun _ => 0) 0 = 3 ∧ batchLength ![1, 3] (fun _ => 0) 1 = 0 := by
  decide

/-- A job completes with its batch: both jobs of one batch of length `3` started at `2`
complete at `5`. -/
example : completion ![1, 3] (fun _ => 0) (fun _ => 2) 0 = 5 := by decide

/-- Jobs in one batch impose no order on each other; a later batch waits for the earlier one. -/
example : IsBatchSequence ![1, 3] (fun _ => 0) (fun _ => 0) ∧
    ¬ IsBatchSequence ![1, 3] ![0, 1] (fun _ => 0) := by
  unfold IsBatchSequence; decide

/-- A job's processing time is at most the length of its batch. -/
private theorem le_batchLength {n : ℕ} (p : Fin n → ℕ) (B : Fin n → ℕ) (j : Fin n) :
    p j ≤ batchLength p B (B j) :=
  Finset.le_sup (f := p) (by simp)

/-- Each job in its own batch, batch `k` starting at `k`. -/
private theorem twoJobs_batches :
    IsBatchSequence (proc (twoJobs 3)) (fun j => j.1) (fun k => k) ∧
      ∀ k, (Finset.univ.filter (fun j : Fin 2 => (fun j : Fin 2 => j.1) j = k)).card ≤ 1 := by
  refine ⟨by unfold IsBatchSequence; decide, fun k => ?_⟩
  by_cases hk : k < 2
  · interval_cases k <;> decide
  · rw [Finset.filter_false_of_mem fun j _ => by have := j.2; dsimp only; omega]
    simp

/-- The two jobs complete at `1` and `2`: total completion time `3`. -/
private theorem twoJobs_three_feasible :
    BoundedParallelBatchingReleaseCompletionFeasible (twoJobs 3) :=
  ⟨fun j => j.1, fun k => k, twoJobs_batches.1, twoJobs_batches.2, by decide, by decide⟩

/-- Capacity `1` puts the jobs in different batches, one after the other, so one completes at
`2` or later and the total is at least `3`. -/
private theorem twoJobs_two_infeasible :
    ¬ BoundedParallelBatchingReleaseCompletionFeasible (twoJobs 2) := by
  rintro ⟨B, S, hseq, hcap, -, hsum⟩
  have hne : B 0 ≠ B 1 := fun h =>
    absurd (Finset.card_le_one.mp (hcap (B 0)) 0 (by simp) 1 (by simp [h])) (by decide)
  have l0 : 1 ≤ batchLength (proc (twoJobs 2)) B (B 0) :=
    le_batchLength (proc (twoJobs 2)) B 0
  have l1 : 1 ≤ batchLength (proc (twoJobs 2)) B (B 1) :=
    le_batchLength (proc (twoJobs 2)) B 1
  change ∑ j : Fin 2, completion (proc (twoJobs 2)) B S j ≤ 2 at hsum
  rw [Fin.sum_univ_two] at hsum
  unfold completion at hsum
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := hseq 0 1 h
    omega
  · have := hseq 1 0 h
    omega

/-- A job cannot start before its release date: released at `2`, a unit job completes at `3`,
over the bound `2`. -/
example : ¬ BoundedParallelBatchingReleaseCompletionFeasible (1, [(1, 2)], 2) := by
  rintro ⟨B, S, -, -, hr, hsum⟩
  have r := hr 0
  have l : 1 ≤ batchLength
      (proc ((1, [(1, 2)], 2) : BoundedParallelBatchingReleaseCompletionInstance)) B (B 0) :=
    le_batchLength (proc (1, [(1, 2)], 2)) B 0
  change ∑ j : Fin 1, completion (proc _) B S j ≤ 2 at hsum
  rw [Fin.sum_univ_one] at hsum
  unfold completion at hsum
  change 2 ≤ S (B 0) at r
  omega

/-- The decision problem accepts the encoding of `twoJobs 3`. -/
example : boundedParallelBatchingReleaseCompletionDec (bitEncode (twoJobs 3)) = true := by
  have hw : WellFormed (twoJobs 3) := by unfold WellFormed; decide
  simp [boundedParallelBatchingReleaseCompletionDec, bitDecode_bitEncode, hw,
    twoJobs_three_feasible]

/-- It rejects the encoding of the well-formed instance `twoJobs 2`. -/
example : WellFormed (twoJobs 2) ∧
    boundedParallelBatchingReleaseCompletionDec (bitEncode (twoJobs 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [boundedParallelBatchingReleaseCompletionDec, bitDecode_bitEncode, twoJobs_two_infeasible]

/-- Malformed but feasible: capacity `2` is not below the number of jobs; one batch holds both
unit jobs, completing at `1` each, and the decision problem rejects it only through
`WellFormed`. -/
example : BoundedParallelBatchingReleaseCompletionFeasible (2, [(1, 0), (1, 0)], 2) ∧
    boundedParallelBatchingReleaseCompletionDec
      (bitEncode ((2, [(1, 0), (1, 0)], 2) : BoundedParallelBatchingReleaseCompletionInstance)) =
        false := by
  have hw : ¬ WellFormed
      ((2, [(1, 0), (1, 0)], 2) : BoundedParallelBatchingReleaseCompletionInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, fun _ => 0, by unfold IsBatchSequence; decide, fun k => ?_, by decide,
    by decide⟩, ?_⟩
  · by_cases hk : k = 0
    · subst hk; decide
    · rw [Finset.filter_false_of_mem fun j _ => by dsimp only; omega]
      simp
  · simp [boundedParallelBatchingReleaseCompletionDec, bitDecode_bitEncode, hw]

/-- Malformed: capacity `0`, a processing time `0`, or the bound `0`. -/
example :
    ¬ WellFormed ((0, [(1, 0), (1, 0)], 2) : BoundedParallelBatchingReleaseCompletionInstance) ∧
    ¬ WellFormed ((1, [(0, 0), (1, 0)], 2) : BoundedParallelBatchingReleaseCompletionInstance) ∧
    ¬ WellFormed ((1, [(1, 0), (1, 0)], 0) : BoundedParallelBatchingReleaseCompletionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : boundedParallelBatchingReleaseCompletionDec [true] = false := by
  have h : bitDecode (α := BoundedParallelBatchingReleaseCompletionInstance) [true] = none := rfl
  simp [boundedParallelBatchingReleaseCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletion
