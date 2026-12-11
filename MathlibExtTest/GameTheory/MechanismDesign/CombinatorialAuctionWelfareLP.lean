/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionWelfareLP
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

open Finset Matrix

private theorem allUnitBundles : (univ : Finset (Finset Unit)) = {∅, {()}} := by decide

private theorem unitBundlesWithItem (j : Unit) :
    (univ.filter (j ∈ ·) : Finset (Finset Unit)) = {{()}} := by
  cases j
  decide

/-! ### The packing matrix -/

example : packingMatrix Bool Unit (Sum.inr ()) (true, {()}) = 1 := by
  simp [packingMatrix]

example : packingMatrix Bool Unit (Sum.inr ()) (true, ∅) = 0 := by
  simp [packingMatrix]

example : packingMatrix Bool Unit (Sum.inl false) (true, {()}) = 0 := by
  simp [packingMatrix]

example : packingMatrix Bool Unit (Sum.inl true) (true, ∅) = 1 := by
  simp [packingMatrix]

/-! ### Indicators of allocations -/

private def values (i : Bool) (S : Finset Unit) : ℝ :=
  if () ∈ S then (if i then 6 else 4) else 2

-- Giving the item to one bidder and nothing to the other is feasible.
example : allocationIndicator (fun i : Bool => if i then ({()} : Finset Unit) else ∅) ∈
    (configurationLP values).primalFeasible := by
  rw [allocationIndicator_mem_primalFeasible_iff]
  intro i _ k _ hik
  cases i <;> cases k <;> simp_all [Function.onFun]

-- Allocating no item at all is feasible: items may stay unsold.
example : allocationIndicator (fun _ : Bool => (∅ : Finset Unit)) ∈
    (configurationLP values).primalFeasible := by
  rw [allocationIndicator_mem_primalFeasible_iff]
  intro i _ k _ _
  simp

-- Double allocation is rejected; the item constraint fails directly.
example : allocationIndicator (fun _ : Bool => ({()} : Finset Unit)) ∉
    (configurationLP values).primalFeasible := by
  intro h
  have hitem := ((mem_primalFeasible_iff _ _).mp h).2.2 ()
  norm_num [unitBundlesWithItem, Fintype.univ_bool, allocationIndicator] at hitem

example : ¬ Set.univ.PairwiseDisjoint (fun _ : Bool => ({()} : Finset Unit)) := by
  rw [← allocationIndicator_mem_primalFeasible_iff values]
  intro h
  have hitem := ((mem_primalFeasible_iff _ _).mp h).2.2 ()
  norm_num [unitBundlesWithItem, Fintype.univ_bool, allocationIndicator] at hitem

-- The indicator objective counts the empty bundle's value for the losing bidder.
example : (configurationLP values).primalObjective
    (allocationIndicator (fun i : Bool => if i then ({()} : Finset Unit) else ∅)) = 8 := by
  calc _ = _ := primalObjective_allocation values _
       _ = 8 := by norm_num [values]

/-! ### Weak and strong duality -/

private def singleValue (_ : Unit) (S : Finset Unit) : ℝ := if () ∈ S then 5 else 0

-- The common optimal value of one bidder, one item worth `5`, is `5`: the indicator of the
-- sale bounds it below and the dual point `(5, 0)` bounds it above.
example : ∃ x up, IsPrimalOptimal singleValue x ∧ IsDualOptimal singleValue up ∧
    (configurationLP singleValue).primalObjective x = 5 ∧
    (configurationLP singleValue).dualObjective up = 5 := by
  obtain ⟨x, ⟨u, p⟩, hx, hup, heq⟩ := exists_isPrimalOptimal_isDualOptimal singleValue
  have hlow := hx.2 (allocationIndicator fun _ => {()})
    ((allocationIndicator_mem_primalFeasible_iff _ _).mpr fun i _ k _ hik =>
      (hik (Subsingleton.elim i k)).elim)
  have hlowVal := (primalObjective_allocation singleValue (fun _ => {()})).symm.trans_le hlow
  have hdual : ((fun _ => (5 : ℝ)), (fun _ => (0 : ℝ))) ∈
      (configurationLP singleValue).dualFeasible := by
    rw [mem_dualFeasible_iff]
    refine ⟨fun _ => by norm_num, fun _ => le_rfl, fun _ S => ?_⟩
    unfold singleValue
    split <;> simp
  have hup' := hup.2 _ hdual
  refine ⟨x, (u, p), hx, hup, ?_, ?_⟩ <;>
    simp only [dualObjective_eq, Finset.univ_unique, Finset.sum_singleton] at hup' heq ⊢ <;>
    norm_num [singleValue] at hlowVal hup' <;> linarith

-- Weak duality applied to a split fractional solution.
example (x : Unit → Finset Unit → ℝ) (hx : x ∈ (configurationLP singleValue).primalFeasible) :
    (configurationLP singleValue).primalObjective x ≤ 5 := by
  have h := primalObjective_le_dualObjective (v := singleValue) hx
    (up := ((fun _ => 0), (fun _ => 5))) (by
      rw [mem_dualFeasible_iff]
      refine ⟨fun _ => le_rfl, fun _ => by norm_num, fun _ S => ?_⟩
      have hS : S ∈ (univ : Finset (Finset Unit)) := mem_univ _
      rw [allUnitBundles] at hS
      simp only [mem_insert, mem_singleton] at hS
      rcases hS with rfl | rfl <;> norm_num [singleValue])
  rw [dualObjective_eq] at h
  simpa using h

/-! ### Separation by a maximizer of net value -/

private def two (_ : Unit) (S : Finset Unit) : ℝ := if () ∈ S then 2 else 0

-- At price two both the empty bundle and the item maximize net value.
example : ∀ T, two () T - ∑ j ∈ T, (fun _ => (2 : ℝ)) j ≤
      two () ∅ - ∑ j ∈ (∅ : Finset Unit), (fun _ => (2 : ℝ)) j ∧
    two () T - ∑ j ∈ T, (fun _ => (2 : ℝ)) j ≤
      two () {()} - ∑ j ∈ ({()} : Finset Unit), (fun _ => (2 : ℝ)) j := by
  intro T
  have hT : T ∈ (univ : Finset (Finset Unit)) := mem_univ _
  rw [allUnitBundles] at hT
  simp only [mem_insert, mem_singleton] at hT
  rcases hT with rfl | rfl <;> norm_num [two]

-- The maximum net value at price two is zero, so utility zero is the least dual utility.
example : maxSurplus two (fun _ => 2) () = 0 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun S _ => ?_
    have hS : S ∈ (univ : Finset (Finset Unit)) := mem_univ _
    rw [allUnitBundles] at hS
    simp only [mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl <;> norm_num [two]
  · simpa [two] using le_maxSurplus two (fun _ => 2) () ∅

-- At price one the item has net value one, so utility one half is not a dual utility.
example : ((fun _ => (1 / 2 : ℝ)), (fun _ => (1 : ℝ))) ∉ (configurationLP two).dualFeasible := by
  rw [mem_dualFeasible_iff_maxSurplus_le]
  rintro ⟨-, -, h⟩
  have hle := (le_maxSurplus two (fun _ => 1) () {()}).trans (h ())
  norm_num [two] at hle

example : ((fun _ => (0 : ℝ)), (fun _ => (2 : ℝ))) ∈ (configurationLP two).dualFeasible := by
  have h := maxSurplus_mem_dualFeasible two (p := fun _ => 2) (fun _ => by norm_num)
    (fun _ => by norm_num [two])
  have hmax : maxSurplus two (fun _ => 2) = fun _ => 0 := by
    funext i
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun S _ => ?_
      have hS : S ∈ (univ : Finset (Finset Unit)) := mem_univ _
      rw [allUnitBundles] at hS
      simp only [mem_insert, mem_singleton] at hS
      rcases hS with rfl | rfl <;> norm_num [two]
    · simpa [two] using le_maxSurplus two (fun _ => 2) i ∅
  rwa [hmax] at h

/-- Equal primal and dual objectives do not certify an infeasible allocation. With one bidder,
one good and zero valuations, putting weight two on the singleton has zero objective, just like
the feasible zero dual pair, but violates bidder capacity. -/
example : let v : Unit → Finset Unit → ℝ := fun _ _ => 0
    let x : Unit → Finset Unit → ℝ := fun _ S => if () ∈ S then 2 else 0
    ((0, 0) ∈ (configurationLP v).dualFeasible) ∧
      (configurationLP v).primalObjective x = (configurationLP v).dualObjective (0, 0) ∧
      ¬ IsPrimalOptimal v x := by
  dsimp only
  refine ⟨(mem_dualFeasible_iff _ _ _).2 ⟨by simp, by simp, by simp⟩, ?_, ?_⟩
  · simp [primalObjective_eq_welfare, VCG.welfare, dualObjective_eq]
  · intro hx
    have h := ((mem_primalFeasible_iff _ _).1 hx.1).2.1 ()
    norm_num [allUnitBundles] at h

/-! ### Where nonnegative utilities matter -/

private def negEmpty (_ : Unit) (_ : Finset Empty) : ℝ := -1

-- Utility `-1` satisfies every value constraint of the empty row ...
example : ∀ S, negEmpty () S - ∑ j ∈ S, (fun j : Empty => j.elim) j ≤ (-1 : ℝ) := by
  intro S
  simp [negEmpty, Finset.eq_empty_of_isEmpty S]

-- ... but is not dual feasible, and its objective `-1` is below the feasible primal value `0`.
example : ((fun _ => (-1 : ℝ)), (fun j : Empty => j.elim)) ∉
    (configurationLP negEmpty).dualFeasible := by
  intro h
  have hu := ((mem_dualFeasible_iff _ _ _).mp h).1 ()
  norm_num at hu

example : (configurationLP negEmpty).dualObjective ((fun _ => (-1 : ℝ)), (fun j : Empty => j.elim))
    < (configurationLP negEmpty).primalObjective 0 := by
  rw [dualObjective_eq, primalObjective_eq_welfare]
  norm_num [VCG.welfare]

-- The maximum net value is `-1` here, so it is not a dual utility without the empty-value
-- hypothesis of `maxSurplus_mem_dualFeasible`.
example : (maxSurplus negEmpty (fun j : Empty => j.elim), (fun j : Empty => j.elim)) ∉
    (configurationLP negEmpty).dualFeasible := by
  intro h
  have hu := ((mem_dualFeasible_iff _ _ _).mp h).1 ()
  have hle : maxSurplus negEmpty (fun j : Empty => j.elim) () ≤ -1 :=
    Finset.sup'_le _ _ fun S _ => by simp [negEmpty, Finset.eq_empty_of_isEmpty S]
  linarith

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
