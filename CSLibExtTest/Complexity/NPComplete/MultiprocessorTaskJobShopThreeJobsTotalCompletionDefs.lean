/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsTotalCompletionDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsTotalCompletion

open MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs
  (MPMJobShopInstance Operation opLength)
open MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobs
  (WellFormed IsMPTJobShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MPMJobShopInstance) :
    multiprocessorTaskJobShopThreeJobsTotalCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiprocessorTaskJobShopThreeJobsTotalCompletionFeasible i := by
  simp [multiprocessorTaskJobShopThreeJobsTotalCompletionDec, bitDecode_bitEncode]

open MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs (eligible MPMWellFormed)

/-- Three one-task jobs on machines `1`, `2`, `3`; bound `K`. -/
private abbrev apart (K : ℕ) : MPMJobShopInstance := (3, [[(1, [1])], [(1, [2])], [(1, [3])]], K)

/-- Job `0`'s task needs machines `1` and `2` at once, job `1`'s machine `2`; bound `K`. -/
private abbrev shared (K : ℕ) : MPMJobShopInstance :=
  (3, [[(1, [1, 2])], [(1, [2])], [(1, [3])]], K)

/-- All tasks run at `0` and complete at `1`: total `3`. -/
private theorem apart_three : MultiprocessorTaskJobShopThreeJobsTotalCompletionFeasible (apart 3) :=
  ⟨fun _ => 0, fun _ => 1, by unfold IsMPTJobShopSchedule eligible opLength; decide,
    by unfold opLength; decide, by decide⟩

/-- Jobs `0` and `1` cannot both complete at `1`, so the total is at least `4`. -/
private theorem shared_three :
    ¬ MultiprocessorTaskJobShopThreeJobsTotalCompletionFeasible (shared 3) := by
  rintro ⟨σ, C, h, hC, hK⟩
  have := h.1 ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ (by decide)
    ⟨2, by decide, by decide⟩ (by decide) (by decide)
  have c0 := hC ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have c1 := hC ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  have c2 := hC ⟨2, by decide⟩ ⟨0, by decide⟩ rfl
  change σ _ + 1 ≤ C _ at c0 c1 c2
  change σ _ + 1 ≤ σ _ ∨ σ _ + 1 ≤ σ _ at this
  change ∑ j : Fin 3, C j ≤ 3 at hK
  rw [Fin.sum_univ_three] at hK
  change C ⟨0, by decide⟩ + C ⟨1, by decide⟩ + C ⟨2, by decide⟩ ≤ 3 at hK
  omega

/-- With bound `4`, job `1` waits for job `0` and completes at `2`. -/
private theorem shared_four :
    MultiprocessorTaskJobShopThreeJobsTotalCompletionFeasible (shared 4) :=
  ⟨fun t => if (t.1 : ℕ) = 1 then 1 else 0, fun j => if (j : ℕ) = 1 then 2 else 1,
    by unfold IsMPTJobShopSchedule eligible opLength; decide, by unfold opLength; decide,
    by decide⟩

/-- The decision problem accepts `apart 3` and `shared 4`. -/
example : multiprocessorTaskJobShopThreeJobsTotalCompletionDec (bitEncode (apart 3)) = true ∧
    multiprocessorTaskJobShopThreeJobsTotalCompletionDec (bitEncode (shared 4)) = true := by
  have hw : WellFormed (apart 3) := by
    unfold WellFormed MPMWellFormed; decide
  have hw' : WellFormed (shared 4) := by
    unfold WellFormed MPMWellFormed; decide
  exact ⟨by simp [multiprocessorTaskJobShopThreeJobsTotalCompletionDec, bitDecode_bitEncode, hw,
      apart_three],
    by simp [multiprocessorTaskJobShopThreeJobsTotalCompletionDec, bitDecode_bitEncode, hw',
      shared_four]⟩

/-- It rejects the encoding of the well-formed instance `shared 3`. -/
example : WellFormed (shared 3) ∧
    multiprocessorTaskJobShopThreeJobsTotalCompletionDec (bitEncode (shared 3)) = false := by
  refine ⟨by unfold WellFormed MPMWellFormed; decide, ?_⟩
  simp [multiprocessorTaskJobShopThreeJobsTotalCompletionDec, bitDecode_bitEncode, shared_three]

/-- Malformed: an empty machine set, which blocks nothing and so is feasible. -/
example : MultiprocessorTaskJobShopThreeJobsTotalCompletionFeasible
      ((3, [[(1, [])], [(1, [2])], [(1, [3])]], 3) : MPMJobShopInstance) ∧
    ¬ WellFormed ((3, [[(1, [])], [(1, [2])], [(1, [3])]], 3) : MPMJobShopInstance) :=
  ⟨⟨fun _ => 0, fun _ => 1, by unfold IsMPTJobShopSchedule eligible opLength; decide,
    by unfold opLength; decide, by decide⟩, by unfold WellFormed MPMWellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiprocessorTaskJobShopThreeJobsTotalCompletionDec [true] = false := by
  have h : bitDecode (α := MPMJobShopInstance) [true] = none := rfl
  simp [multiprocessorTaskJobShopThreeJobsTotalCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskJobShopThreeJobsTotalCompletion
