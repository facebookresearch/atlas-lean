/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopMakespan

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance Job Stage processingTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultipurposeOpenShopMakespanInstance) :
    multipurposeOpenShopMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ MultipurposeOpenShopMakespanFeasible i := by
  simp [multipurposeOpenShopMakespanDec, bitDecode_bitEncode]

/-- Two unit intervals with no common point start at different times. -/
private theorem unit_ne {x y : ℕ} (h : Disjoint (Finset.Ico x (x + 1)) (Finset.Ico y (y + 1))) :
    x ≠ y := fun e =>
  Finset.disjoint_left.mp h (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

/-- Two unit jobs on one machine, one stage, and the bound `K`. -/
private abbrev two (K : ℕ) : MultipurposeOpenShopMakespanInstance := (1, [[0]], [[1], [1]], K)

/-- One after the other: makespan `2`. -/
private theorem two_feasible : MultipurposeOpenShopMakespanFeasible (two 2) :=
  ⟨fun j _ => j, fun _ _ => 0, by unfold IsMPMOpenShopSchedule processingTime; decide, by
    unfold completionTime processingTime; decide⟩

/-- Both jobs would have to start at `0` on the one machine. -/
private theorem two_infeasible : ¬ MultipurposeOpenShopMakespanFeasible (two 1) := by
  rintro ⟨σ, a, ⟨-, -, hd⟩, hK⟩
  have hp : ∀ j s, processingTime (two 1) j s = 1 := by decide
  have ha : ∀ x y : Fin (two 1).1, x = y := by decide
  have c : ∀ j, σ j 0 + 1 ≤ 1 := fun j => by
    have := (Finset.le_sup (f := fun s => σ j s + processingTime (two 1) j s)
      (Finset.mem_univ 0)).trans (hK j)
    rwa [hp] at this
  have := hd 0 0 1 0 (by decide) (ha _ _)
  rw [hp, hp] at this
  have := unit_ne this
  have := c 0
  have := c 1
  omega

/-- The decision problem accepts the encoding of `two 2`. -/
example : multipurposeOpenShopMakespanDec (bitEncode (two 2)) = true := by
  have hw : WellFormed (two 2) := by unfold WellFormed StagesWellFormed; decide
  simp [multipurposeOpenShopMakespanDec, bitDecode_bitEncode, hw, two_feasible]

/-- It rejects the encoding of the well-formed instance `two 1`. -/
example : WellFormed (two 1) ∧ multipurposeOpenShopMakespanDec (bitEncode (two 1)) = false := by
  refine ⟨by unfold WellFormed StagesWellFormed; decide, ?_⟩
  simp [multipurposeOpenShopMakespanDec, bitDecode_bitEncode, two_infeasible]

/-- Processing times are arbitrary: one job of length `2` meets the bound `2`. -/
example : MultipurposeOpenShopMakespanFeasible (1, [[0]], [[2]], 2) :=
  ⟨fun _ _ => 0, fun _ _ => 0, by unfold IsMPMOpenShopSchedule processingTime; decide, by
    unfold completionTime processingTime; decide⟩

/-- Malformed: an empty machine set. With no jobs the feasibility predicate holds vacuously. -/
example : MultipurposeOpenShopMakespanFeasible (1, [[]], [], 0) ∧
    ¬ WellFormed ((1, [[]], [], 0) : MultipurposeOpenShopMakespanInstance) ∧
    multipurposeOpenShopMakespanDec
      (bitEncode ((1, [[]], [], 0) : MultipurposeOpenShopMakespanInstance)) = false := by
  have hw : ¬ WellFormed ((1, [[]], [], 0) : MultipurposeOpenShopMakespanInstance) :=
    fun h => absurd h.2.1 (by decide)
  refine ⟨⟨fun j => j.elim0, fun j => j.elim0, ⟨fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0⟩, fun j => j.elim0⟩, hw, ?_⟩
  simp [multipurposeOpenShopMakespanDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : multipurposeOpenShopMakespanDec [true] = false := by
  have h : bitDecode (α := MultipurposeOpenShopMakespanInstance) [true] = none := rfl
  simp [multipurposeOpenShopMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopMakespan
