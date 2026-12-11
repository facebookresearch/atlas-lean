/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopReleaseWeightedDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopReleaseWeighted

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open UnitMultiPurposeJobShopMakespan (UnitMultiPurposeJobShopInstance Operation IsMPMInstance)
open UnitMultiprocessorTaskJobShopMakespan (IsUnitMPTSchedule)

/-- One one-task job on processor `1`, released at `3` with weight `2`; bound `K` on the weighted
completion time. -/
private abbrev oneJob (K : ℕ) : UnitMultiprocessorTaskJobShopReleaseWeightedInstance :=
  ((2, [[[1]]], K), [(3, 2)])

example (i : UnitMultiprocessorTaskJobShopReleaseWeightedInstance) :
    unitMultiprocessorTaskJobShopReleaseWeightedDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitMultiprocessorTaskJobShopReleaseWeightedFeasible i := by
  simp [unitMultiprocessorTaskJobShopReleaseWeightedDec, bitDecode_bitEncode]

private theorem oneJob_wellFormed (K : ℕ) : WellFormed (oneJob K) := by
  unfold WellFormed UnitMultiprocessorTaskJobShopMakespan.WellFormed IsMPMInstance; dsimp only
  decide

/-- Started at its release date `3`, the job completes at `4`, for weighted completion
time `2 * 4 = 8`. -/
private theorem oneJob_eight_feasible :
    UnitMultiprocessorTaskJobShopReleaseWeightedFeasible (oneJob 8) := by
  have h : ∀ t t' : Operation (oneJob 8).1, t ≠ t' → False := by decide
  exact ⟨fun _ => 3, ⟨fun t t' hne _ => (h t t' hne).elim, by decide⟩, by decide,
    fun _ => 4, by decide, by decide⟩

/-- The release date forces completion at `4` or later, so weighted completion time `8` or
more. -/
private theorem oneJob_seven_infeasible :
    ¬ UnitMultiprocessorTaskJobShopReleaseWeightedFeasible (oneJob 7) := by
  rintro ⟨σ, -, hr, C, hC, hsum⟩
  have r := hr ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have c := hC ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  change 3 ≤ σ _ at r
  change ∑ j : Fin 1, 2 * C j ≤ 7 at hsum
  rw [Fin.sum_univ_one] at hsum
  change C 0 = σ _ + 1 at c
  omega

/-- The decision problem accepts the encoding of `oneJob 8`. -/
example : unitMultiprocessorTaskJobShopReleaseWeightedDec (bitEncode (oneJob 8)) = true := by
  simp [unitMultiprocessorTaskJobShopReleaseWeightedDec, bitDecode_bitEncode, oneJob_wellFormed,
    oneJob_eight_feasible]

/-- It rejects the encoding of the well-formed instance `oneJob 7`. -/
example : unitMultiprocessorTaskJobShopReleaseWeightedDec (bitEncode (oneJob 7)) = false := by
  simp [unitMultiprocessorTaskJobShopReleaseWeightedDec, bitDecode_bitEncode,
    oneJob_seven_infeasible]

/-- Malformed: one job but no release-date and weight pair. -/
example : ¬ WellFormed (((2, [[[1]]], 8), []) :
    UnitMultiprocessorTaskJobShopReleaseWeightedInstance) := by
  unfold WellFormed UnitMultiprocessorTaskJobShopMakespan.WellFormed IsMPMInstance; decide

/-- Malformed: three processors. -/
example : ¬ WellFormed (((3, [[[1]]], 8), [(0, 1)]) :
    UnitMultiprocessorTaskJobShopReleaseWeightedInstance) := by
  unfold WellFormed UnitMultiprocessorTaskJobShopMakespan.WellFormed IsMPMInstance; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : unitMultiprocessorTaskJobShopReleaseWeightedDec [true] = false := by
  have h : bitDecode (α := UnitMultiprocessorTaskJobShopReleaseWeightedInstance) [true] =
    none := rfl
  simp [unitMultiprocessorTaskJobShopReleaseWeightedDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopReleaseWeighted
