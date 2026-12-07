/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobsDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobs

open UnboundedParallelBatchingReleaseWeightedTardiness
  (UnboundedParallelBatchingReleaseWeightedTardinessInstance)
open UnboundedParallelBatchingReleaseWeightedLateJobs
  (UnboundedParallelBatchingReleaseWeightedLateJobsFeasible)
open UnboundedParallelBatchingWeightedTardiness (WellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : UnboundedParallelBatchingReleaseWeightedTardinessInstance) :
    unboundedParallelBatchingWeightedLateJobsDec (bitEncode i) = true ↔
      WellFormed i ∧ UnboundedParallelBatchingReleaseWeightedLateJobsFeasible i := by
  simp [unboundedParallelBatchingWeightedLateJobsDec, bitDecode_bitEncode]

open BoundedParallelBatchingReleaseCompletion (IsBatchSequence completion batchLength)
open UnboundedParallelBatchingReleaseWeightedTardiness (Job proc release dueDate weight)

/-- Short name for the instance type. -/
private abbrev Inst : Type := UnboundedParallelBatchingReleaseWeightedTardinessInstance

/-- A job completes no earlier than its batch starts plus its own processing time: the batch
length is the largest processing time in the batch. -/
private theorem start_add_proc_le (i : Inst) (B : Job i → ℕ) (S : ℕ → ℕ) (j : Job i) :
    S (B j) + proc i j ≤ completion (proc i) B S j := by
  unfold completion batchLength
  have : proc i j ≤ (Finset.univ.filter fun j' => B j' = B j).sup (proc i) :=
    Finset.le_sup (f := proc i) (by simp)
  exact Nat.add_le_add_left this _

/-- A single batch is a batch sequence. -/
private theorem one_batch (i : Inst) (S : ℕ → ℕ) : IsBatchSequence (proc i) (fun _ => 0) S := by
  intro j j' h
  exact absurd h (lt_irrefl 0)

/-- Two unit jobs released at `0`, due at `1`, weight `1`, bound `0`. -/
private abbrev yes : Inst := ([(1, 0, 1, 1), (1, 0, 1, 1)], 0)

/-- Jobs of lengths `1` and `2` in one batch both complete at `2`, the longer length. -/
example : completion (proc ([(1, 0, 5, 1), (2, 0, 5, 1)], 0)) (fun _ => 0) (fun _ => 0) 0 = 2 := by
  decide

/-- Positive processing times make the parent instance well formed. -/
private theorem procs_pos {i : Inst} (h : ∀ x ∈ i.1, 0 < x.1) :
    UnboundedParallelBatchingReleaseWeightedTardiness.WellFormed i := h

/-- One unit job released at `0`, due at `0`, weight `1`, bound `0`. -/
private abbrev no : Inst := ([(1, 0, 0, 1)], 0)

/-- Both jobs in one batch at time `0` complete at `1`, on time. -/
private theorem yes_feasible : UnboundedParallelBatchingReleaseWeightedLateJobsFeasible yes :=
  ⟨fun _ => 0, fun _ => 0, one_batch _ _, by decide, by decide⟩

/-- The decision problem accepts `yes`. -/
example : unboundedParallelBatchingWeightedLateJobsDec (bitEncode yes) = true := by
  have hw : WellFormed yes := ⟨procs_pos (by decide), by decide⟩
  simp [unboundedParallelBatchingWeightedLateJobsDec, bitDecode_bitEncode, hw, yes_feasible]

/-- The job completes at `1` or later, after its due date `0`: the weight of late jobs is at least
`1`. -/
private theorem no_infeasible : ¬ UnboundedParallelBatchingReleaseWeightedLateJobsFeasible no := by
  rintro ⟨B, S, -, hr, hK⟩
  have hc := start_add_proc_le no B S 0
  have e : proc no 0 = 1 ∧ dueDate no 0 = 0 ∧ weight no 0 = 1 := by decide
  have hmem : (0 : Job no) ∈
      Finset.univ.filter (fun j => dueDate no j < completion (proc no) B S j) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have := Finset.single_le_sum (f := weight no) (fun _ _ => Nat.zero_le _) hmem
  have hK0 : no.2 = 0 := rfl
  omega

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ unboundedParallelBatchingWeightedLateJobsDec (bitEncode no) = false := by
  refine ⟨⟨procs_pos (by decide), by decide⟩, ?_⟩
  simp [unboundedParallelBatchingWeightedLateJobsDec, bitDecode_bitEncode, no_infeasible]

/-- A job of processing time `0` is malformed, although it completes at `0`, on time. -/
example : UnboundedParallelBatchingReleaseWeightedLateJobsFeasible (([(0, 0, 0, 1)], 0) : Inst) ∧
    ¬ WellFormed (([(0, 0, 0, 1)], 0) : Inst) := by
  refine ⟨⟨fun _ => 0, fun _ => 0, one_batch _ _, by decide, by decide⟩, ?_⟩
  exact fun h => absurd (h.1 _ (List.mem_singleton_self _)) (lt_irrefl 0)

/-- A release date `1` is malformed here, although starting the batch at `1` finishes by the due
date `5`. -/
example : UnboundedParallelBatchingReleaseWeightedLateJobsFeasible (([(1, 1, 5, 1)], 0) : Inst) ∧
    ¬ WellFormed (([(1, 1, 5, 1)], 0) : Inst) :=
  ⟨⟨fun _ => 0, fun _ => 1, one_batch _ _, by decide, by decide⟩,
    fun h => absurd h.2 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : unboundedParallelBatchingWeightedLateJobsDec [true] = false := by
  have h : bitDecode (α := Inst) [true] = none := rfl
  simp [unboundedParallelBatchingWeightedLateJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobs
