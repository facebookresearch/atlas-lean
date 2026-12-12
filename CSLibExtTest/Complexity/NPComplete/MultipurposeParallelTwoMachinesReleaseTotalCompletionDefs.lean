/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesReleaseTotalCompletionDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesReleaseTotalCompletion

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength IsMPMJobShopSchedule
  MPMWellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MultipurposeParallelTwoMachinesReleaseTotalCompletionInstance) :
    multipurposeParallelTwoMachinesReleaseTotalCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeParallelTwoMachinesReleaseTotalCompletionFeasible i := by
  simp [multipurposeParallelTwoMachinesReleaseTotalCompletionDec, bitDecode_bitEncode]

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

/-- One one-operation job on machine `1`, release date `r`, bound `K`. -/
private abbrev late (r K : ℕ) : MultipurposeParallelTwoMachinesReleaseTotalCompletionInstance :=
  ((2, [[(1, [1])]], K), [r])

/-- Started at its release date `1`, the job completes at `2`. -/
private theorem late_two :
    MultipurposeParallelTwoMachinesReleaseTotalCompletionFeasible (late 1 2) :=
  ⟨fun _ => 1, fun _ => 1, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide,
    by decide, by unfold opLength; decide⟩

/-- The release date `1` keeps the job from completing before `2`. -/
private theorem late_one :
    ¬ MultipurposeParallelTwoMachinesReleaseTotalCompletionFeasible (late 1 1) := by
  rintro ⟨a, σ, -, hr, hK⟩
  have h0 := hr (op _ ⟨0, by decide⟩ (by decide))
  have hs := Finset.single_le_sum (f := fun t => σ t + opLength (late 1 1).1 t)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (op _ ⟨0, by decide⟩ (by decide)))
  change 1 ≤ σ _ at h0
  change σ _ + 1 ≤ _ at hs
  change _ ≤ 1 at hK
  omega

/-- Two jobs on machine `1`, both released at `0`, bound `2`. -/
private abbrev clash : MultipurposeParallelTwoMachinesReleaseTotalCompletionInstance :=
  ((2, [[(1, [1])], [(1, [1])]], 2), [0, 0])

/-- The two jobs complete at `1` and `2` at the earliest: total `3`, not `2`. -/
private theorem clash_two :
    ¬ MultipurposeParallelTwoMachinesReleaseTotalCompletionFeasible clash := by
  rintro ⟨a, σ, h, -, hK⟩
  have := shared_machine clash.1 a σ h (op clash.1 ⟨0, by decide⟩ (by decide))
    (op clash.1 ⟨1, by decide⟩ (by decide)) (by decide) rfl rfl rfl rfl
  have hs := Finset.sum_le_sum_of_subset
    (f := fun t : Operation clash.1 => σ t + opLength clash.1 t)
    (Finset.subset_univ
      {op clash.1 ⟨0, by decide⟩ (by decide), op clash.1 ⟨1, by decide⟩ (by decide)})
  rw [Finset.sum_pair (by decide)] at hs
  change (σ _ + 1) + (σ _ + 1) ≤ _ at hs
  change _ ≤ 2 at hK
  omega

/-- The decision problem accepts the encoding of `late 1 2`. -/
example :
    multipurposeParallelTwoMachinesReleaseTotalCompletionDec (bitEncode (late 1 2)) = true := by
  have hw : WellFormed (late 1 2) := by unfold WellFormed MPMWellFormed; decide
  simp [multipurposeParallelTwoMachinesReleaseTotalCompletionDec, bitDecode_bitEncode, hw,
    late_two]

/-- It rejects the encodings of the well-formed instances `late 1 1` and the clashing pair. -/
example : WellFormed (late 1 1) ∧
    multipurposeParallelTwoMachinesReleaseTotalCompletionDec (bitEncode (late 1 1)) = false ∧
    multipurposeParallelTwoMachinesReleaseTotalCompletionDec
      (bitEncode clash) = false := by
  refine ⟨by unfold WellFormed MPMWellFormed; decide, ?_, ?_⟩
  · simp [multipurposeParallelTwoMachinesReleaseTotalCompletionDec, bitDecode_bitEncode, late_one]
  · simp [multipurposeParallelTwoMachinesReleaseTotalCompletionDec, bitDecode_bitEncode, clash_two]

/-- Malformed: no release date listed (it reads as `0`), though the job then meets the bound
`1`. -/
example : MultipurposeParallelTwoMachinesReleaseTotalCompletionFeasible
      (((2, [[(1, [1])]], 1), []) :
        MultipurposeParallelTwoMachinesReleaseTotalCompletionInstance) ∧
    ¬ WellFormed (((2, [[(1, [1])]], 1), []) :
      MultipurposeParallelTwoMachinesReleaseTotalCompletionInstance) :=
  ⟨⟨fun _ => 1, fun _ => 0, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide,
    by decide, by unfold opLength; decide⟩, by unfold WellFormed MPMWellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeParallelTwoMachinesReleaseTotalCompletionDec [true] = false := by
  have h : bitDecode (α := MultipurposeParallelTwoMachinesReleaseTotalCompletionInstance) [true] =
      none := rfl
  simp [multipurposeParallelTwoMachinesReleaseTotalCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesReleaseTotalCompletion
