/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletionDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletion

open MultipurposeParallelTwoMachinesWeightedCompletion
  (MultipurposeParallelTwoMachinesWeightedCompletionInstance
    MultipurposeParallelTwoMachinesWeightedCompletionFeasible weight)
open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength IsMPMJobShopSchedule
  MPMWellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MultipurposeParallelTwoMachinesWeightedCompletionInstance) :
    multipurposeParallelMachinesWeightedCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeParallelTwoMachinesWeightedCompletionFeasible i := by
  simp [multipurposeParallelMachinesWeightedCompletionDec, bitDecode_bitEncode]

/-- The operation of the one-operation job `j`. -/
private abbrev op (i : MPMJobShopInstance) (j : Fin i.2.1.length)
    (h : 0 < (i.2.1.get j).length) : Operation i :=
  ⟨j, ⟨0, h⟩⟩

/-- Two unit operations that may only use machine `1` do not overlap in an MPM schedule. -/
private theorem shared_machine (i : MPMJobShopInstance) (a σ : Operation i → ℕ)
    (h : IsMPMJobShopSchedule i a σ) (t t' : Operation i) (hne : t ≠ t')
    (ht : MultiPurposeJobShopThreeJobs.eligible i t = [1])
    (ht' : MultiPurposeJobShopThreeJobs.eligible i t' = [1])
    (lt : opLength i t = 1) (lt' : opLength i t' = 1) :
    σ t + 1 ≤ σ t' ∨ σ t' + 1 ≤ σ t := by
  have ma := h.1 t
  have mb := h.1 t'
  rw [ht, List.mem_singleton] at ma
  rw [ht', List.mem_singleton] at mb
  have := h.2.1 t t' hne (ma.trans mb.symm) (by omega) (by omega)
  rwa [lt, lt'] at this

/-- `m` machines, two one-operation jobs that both need machine `1`, unit weights, bound
`K`. -/
private abbrev clash (m K : ℕ) : MultipurposeParallelTwoMachinesWeightedCompletionInstance :=
  ((m, [[(1, [1])], [(1, [1])]], K), [1, 1])

/-- Run back to back on machine `1`, the jobs complete at `1` and `2`: total `3`. -/
private theorem clash_three :
    MultipurposeParallelTwoMachinesWeightedCompletionFeasible (clash 1 3) :=
  ⟨fun _ => 1, fun t => t.1, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide,
    by unfold weight opLength; decide⟩

/-- The two jobs cannot both complete at `1`, so the total is at least `3`. -/
private theorem clash_two :
    ¬ MultipurposeParallelTwoMachinesWeightedCompletionFeasible (clash 3 2) := by
  rintro ⟨a, σ, h, hK⟩
  have := shared_machine _ a σ h (op _ ⟨0, by decide⟩ (by decide)) (op _ ⟨1, by decide⟩ (by decide))
    (by decide) rfl rfl rfl rfl
  have hs := Finset.sum_le_sum_of_subset
    (f := fun t : Operation (clash 3 2).1 => weight (clash 3 2) t.1 * (σ t + opLength _ t))
    (Finset.subset_univ {op _ ⟨0, by decide⟩ (by decide), op _ ⟨1, by decide⟩ (by decide)})
  rw [Finset.sum_pair (by decide)] at hs
  change 1 * (σ _ + 1) + 1 * (σ _ + 1) ≤ _ at hs
  change _ ≤ 2 at hK
  omega

/-- The decision problem accepts one machine with bound `3`. -/
example : multipurposeParallelMachinesWeightedCompletionDec (bitEncode (clash 1 3)) = true := by
  have hw : WellFormed (clash 1 3) := by
    unfold WellFormed MultipurposeParallelMachinesMakespan.WellFormed MPMWellFormed; decide
  simp [multipurposeParallelMachinesWeightedCompletionDec, bitDecode_bitEncode, hw, clash_three]

/-- It rejects three machines with bound `2`, since both jobs may only use machine `1`. -/
example : WellFormed (clash 3 2) ∧
    multipurposeParallelMachinesWeightedCompletionDec (bitEncode (clash 3 2)) = false := by
  refine ⟨by
    unfold WellFormed MultipurposeParallelMachinesMakespan.WellFormed MPMWellFormed; decide, ?_⟩
  simp [multipurposeParallelMachinesWeightedCompletionDec, bitDecode_bitEncode, clash_two]

/-- Malformed: one weight for two jobs, though the instance meets the bound `3`. -/
example : MultipurposeParallelTwoMachinesWeightedCompletionFeasible
      (((1, [[(1, [1])], [(1, [1])]], 3), [1]) :
        MultipurposeParallelTwoMachinesWeightedCompletionInstance) ∧
    ¬ WellFormed (((1, [[(1, [1])], [(1, [1])]], 3), [1]) :
      MultipurposeParallelTwoMachinesWeightedCompletionInstance) :=
  ⟨⟨fun _ => 1, fun t => t.1, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide,
    by unfold weight opLength; decide⟩, by
    unfold WellFormed MultipurposeParallelMachinesMakespan.WellFormed MPMWellFormed; decide⟩

/-- Malformed: no machine. -/
example : ¬ WellFormed (clash 0 3) := by
  unfold WellFormed MultipurposeParallelMachinesMakespan.WellFormed MPMWellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeParallelMachinesWeightedCompletionDec [true] = false := by
  have h : bitDecode (α := MultipurposeParallelTwoMachinesWeightedCompletionInstance) [true] =
      none := rfl
  simp [multipurposeParallelMachinesWeightedCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletion
