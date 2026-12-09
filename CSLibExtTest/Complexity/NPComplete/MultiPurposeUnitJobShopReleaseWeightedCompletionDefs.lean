/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopReleaseWeightedCompletionDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopReleaseWeightedCompletion

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength IsMPMJobShopSchedule
  MPMWellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MultiPurposeUnitJobShopReleaseWeightedCompletionInstance) :
    multiPurposeUnitJobShopReleaseWeightedCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiPurposeUnitJobShopReleaseWeightedCompletionFeasible i := by
  simp [multiPurposeUnitJobShopReleaseWeightedCompletionDec, bitDecode_bitEncode]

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

/-- One unit job on machine `1` with release date `r` and weight `1`; bound `K`. -/
private abbrev one (r K : ℕ) : MultiPurposeUnitJobShopReleaseWeightedCompletionInstance :=
  ((2, [[(1, [1])]], K), [(r, 1)])

/-- Started at its release date `1`, the job completes at `2`: weighted total `2`. -/
private theorem one_two : MultiPurposeUnitJobShopReleaseWeightedCompletionFeasible (one 1 2) :=
  ⟨fun _ => 1, fun _ => 1, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide,
    by decide, fun _ => 2, by unfold opLength; decide, by decide⟩

/-- The release date `1` keeps the completion time at `2` or more, above `K = 1`. -/
private theorem one_one : ¬ MultiPurposeUnitJobShopReleaseWeightedCompletionFeasible (one 1 1) := by
  rintro ⟨a, σ, -, hr, C, hC, hK⟩
  have h0 := hr (op _ ⟨0, by decide⟩ (by decide))
  have hc := hC ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  change 1 ≤ σ _ at h0
  change C _ = σ _ + 1 at hc
  change ∑ j : Fin 1, 1 * C j ≤ 1 at hK
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul] at hK
  have : (default : Fin 1) = ⟨0, by decide⟩ := rfl
  rw [this] at hK
  dsimp only [op] at *
  omega

/-- The decision problem accepts the encoding of `one 1 2`. -/
example : multiPurposeUnitJobShopReleaseWeightedCompletionDec (bitEncode (one 1 2)) = true := by
  have hw : WellFormed (one 1 2) := by unfold WellFormed MPMWellFormed; decide
  simp [multiPurposeUnitJobShopReleaseWeightedCompletionDec, bitDecode_bitEncode, hw, one_two]

/-- It rejects the encoding of the well-formed instance `one 1 1`. -/
example : WellFormed (one 1 1) ∧
    multiPurposeUnitJobShopReleaseWeightedCompletionDec (bitEncode (one 1 1)) = false := by
  refine ⟨by unfold WellFormed MPMWellFormed; decide, ?_⟩
  simp [multiPurposeUnitJobShopReleaseWeightedCompletionDec, bitDecode_bitEncode, one_one]

/-- Malformed: an operation of length `2`, or no `(r, w)` pair; the latter reads as weight `0`
and meets the bound `0`. -/
example : ¬ WellFormed (((2, [[(2, [1])]], 4), [(0, 1)]) :
      MultiPurposeUnitJobShopReleaseWeightedCompletionInstance) ∧
    MultiPurposeUnitJobShopReleaseWeightedCompletionFeasible (((2, [[(1, [1])]], 0), []) :
      MultiPurposeUnitJobShopReleaseWeightedCompletionInstance) ∧
    ¬ WellFormed (((2, [[(1, [1])]], 0), []) :
      MultiPurposeUnitJobShopReleaseWeightedCompletionInstance) := by
  refine ⟨by unfold WellFormed MPMWellFormed; decide, ⟨fun _ => 1, fun _ => 0, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide,
    by decide, fun _ => 1, by unfold opLength; decide, by decide⟩,
    by unfold WellFormed MPMWellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiPurposeUnitJobShopReleaseWeightedCompletionDec [true] = false := by
  have h : bitDecode (α := MultiPurposeUnitJobShopReleaseWeightedCompletionInstance) [true] =
      none := rfl
  simp [multiPurposeUnitJobShopReleaseWeightedCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopReleaseWeightedCompletion
