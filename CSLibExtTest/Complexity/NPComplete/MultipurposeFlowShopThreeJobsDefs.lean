/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobsDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobs

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed IsMPMFlowShopSchedule
  completionTime)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeFlowShopThreeJobsInstance) :
    multipurposeFlowShopThreeJobsDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeFlowShopThreeJobsFeasible i := by
  simp [multipurposeFlowShopThreeJobsDec, bitDecode_bitEncode]

/-- Two unit intervals with no common point start at different times. -/
private theorem unit_ne {x y : ℕ} (h : Disjoint (Finset.Ico x (x + 1)) (Finset.Ico y (y + 1))) :
    x ≠ y := fun e =>
  Finset.disjoint_left.mp h (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

/-- Three jobs on one machine, one stage, processing times `1`, and the bound `K`. -/
private abbrev three (K : ℕ) : MultipurposeFlowShopThreeJobsInstance :=
  (1, [[0]], [[1], [1], [1]], K)

/-- One after the other: makespan `3`. -/
private theorem three_feasible : MultipurposeFlowShopThreeJobsFeasible (three 3) :=
  ⟨fun j _ => j, fun _ _ => 0, by unfold IsMPMFlowShopSchedule processingTime; decide, by
    unfold completionTime processingTime; decide⟩

/-- Three unit jobs on one machine need three distinct start times, which do not fit before
`2`. -/
private theorem three_infeasible : ¬ MultipurposeFlowShopThreeJobsFeasible (three 2) := by
  rintro ⟨σ, a, ⟨-, -, hd⟩, hK⟩
  have hp : ∀ j s, processingTime (three 2) j s = 1 := by decide
  have ha : ∀ x y : Fin (three 2).1, x = y := by decide
  have c : ∀ j, σ j 0 + 1 ≤ 2 := fun j => by
    have := (Finset.le_sup (f := fun s => σ j s + processingTime (three 2) j s)
      (Finset.mem_univ 0)).trans (hK j)
    rwa [hp] at this
  have d : ∀ j j' : Job (three 2), j ≠ j' → σ j 0 ≠ σ j' 0 := fun j j' h => by
    have := hd j 0 j' 0 (by simp [h]) (ha _ _)
    rw [hp, hp] at this
    exact unit_ne this
  have h01 := d 0 1 (by decide)
  have h02 := d 0 2 (by decide)
  have h12 := d 1 2 (by decide)
  have := c 0
  have := c 1
  have := c 2
  omega

/-- The decision problem accepts the encoding of `three 3`. -/
example : multipurposeFlowShopThreeJobsDec (bitEncode (three 3)) = true := by
  have hw : WellFormed (three 3) := by unfold WellFormed StagesWellFormed; decide
  simp [multipurposeFlowShopThreeJobsDec, bitDecode_bitEncode, hw, three_feasible]

/-- It rejects the encoding of the well-formed instance `three 2`. -/
example : WellFormed (three 2) ∧
    multipurposeFlowShopThreeJobsDec (bitEncode (three 2)) = false := by
  refine ⟨by unfold WellFormed StagesWellFormed; decide, ?_⟩
  simp [multipurposeFlowShopThreeJobsDec, bitDecode_bitEncode, three_infeasible]

/-- Convention: a missing processing time reads as `0` (`getD`). -/
example : processingTime ((1, [[0], [0, 1]], [[1], [1], [1]], 3) :
    MultipurposeFlowShopThreeJobsInstance) 0 1 = 0 := rfl

/-- Malformed: two jobs. The feasibility predicate alone accepts the instance. -/
example : MultipurposeFlowShopThreeJobsFeasible (1, [[0]], [[1], [1]], 2) ∧
    ¬ WellFormed ((1, [[0]], [[1], [1]], 2) : MultipurposeFlowShopThreeJobsInstance) ∧
    multipurposeFlowShopThreeJobsDec
      (bitEncode ((1, [[0]], [[1], [1]], 2) : MultipurposeFlowShopThreeJobsInstance)) = false := by
  have hw : ¬ WellFormed ((1, [[0]], [[1], [1]], 2) : MultipurposeFlowShopThreeJobsInstance) :=
    fun h => absurd h.2.1 (by decide)
  refine ⟨⟨fun j _ => j, fun _ _ => 0, by unfold IsMPMFlowShopSchedule processingTime; decide, by
    unfold completionTime processingTime; decide⟩, hw, ?_⟩
  simp [multipurposeFlowShopThreeJobsDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeFlowShopThreeJobsDec [true] = false := by
  have h : bitDecode (α := MultipurposeFlowShopThreeJobsInstance) [true] = none := rfl
  simp [multipurposeFlowShopThreeJobsDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobs
