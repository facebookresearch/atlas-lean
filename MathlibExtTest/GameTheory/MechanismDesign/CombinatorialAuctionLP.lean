/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionLP
import Mathlib.Tactic.NormNum

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

open Finset

private theorem allUnitBundles : (univ : Finset (Finset Unit)) = {∅, {()}} := by decide

private theorem unitBundlesWithItem (j : Unit) :
    (univ.filter (j ∈ ·) : Finset (Finset Unit)) = {{()}} := by
  cases j
  decide

private def values (i : Bool) (S : Finset Unit) : ℝ :=
  if () ∈ S then (if i then 6 else 4) else 2

private noncomputable def splitItem (_ : Bool) (S : Finset Unit) : ℝ :=
  if () ∈ S then 1 / 2 else 1 / 4

-- Both item shares add to one even though the per-bidder constraints have slack.
example : splitItem ∈ (configurationLP values).primalFeasible := by
  rw [mem_primalFeasible_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i S
    unfold splitItem
    split <;> norm_num
  · intro i
    norm_num [allUnitBundles, splitItem]
  · intro j
    norm_num [unitBundlesWithItem, Fintype.univ_bool, splitItem]

-- The empty bundles contribute to the objective although they use no item capacity.
example : (configurationLP values).primalObjective splitItem =
    VCG.welfare (fun (i : Bool) (_ : Unit) => if i then 7 / 2 else 5 / 2) () := by
  rw [primalObjective_eq_welfare]
  congr 1
  funext i a
  cases i <;> norm_num [allUnitBundles, splitItem, values]

-- Two bids with full weight each respect bidder capacity but violate item capacity.
example : (fun (_ : Bool) (S : Finset Unit) => if () ∈ S then (1 : ℝ) else 0) ∉
    (configurationLP values).primalFeasible := by
  intro h
  have hitem := ((mem_primalFeasible_iff _ _).mp h).2.2 ()
  norm_num [unitBundlesWithItem, Fintype.univ_bool] at hitem

-- The two bundles alone overload their bidder, even though the item is not overloaded.
example : (fun (_ : Unit) (_ : Finset Unit) => (1 : ℝ)) ∉
    (configurationLP (fun _ _ => 0)).primalFeasible := by
  intro h
  have hbidder := ((mem_primalFeasible_iff _ _).mp h).2.1 ()
  norm_num [allUnitBundles] at hbidder

-- A negative weight cannot pass even if the aggregate upper bounds hold.
example : (fun (_ : Unit) (S : Finset Unit) => if () ∈ S then (0 : ℝ) else -1) ∉
    (configurationLP (fun _ _ => 0)).primalFeasible := by
  intro h
  have hweight := ((mem_primalFeasible_iff _ _).mp h).1 () ∅
  norm_num at hweight

private def singleValue (_ : Unit) (S : Finset Unit) : ℝ := if () ∈ S then 4 else 2

-- The utility bound is tight for both bundles; zero is not the empty-bundle valuation.
example : ((fun _ => 2), (fun _ => 2)) ∈ (configurationLP singleValue).dualFeasible := by
  rw [mem_dualFeasible_iff]
  refine ⟨fun _ => by norm_num, fun _ => by norm_num, ?_⟩
  intro _ S
  have hS : S ∈ (univ : Finset (Finset Unit)) := mem_univ _
  rw [allUnitBundles] at hS
  simp only [mem_insert, mem_singleton] at hS
  rcases hS with rfl | rfl <;> norm_num [singleValue]

example : (configurationLP singleValue).dualObjective (fun _ => 2, fun _ => 2) = 4 := by
  rw [dualObjective_eq]
  norm_num [Finset.univ_unique]

-- The singleton constraint holds, but the empty-bundle constraint fails at utility one.
example : ((fun _ => 1), (fun _ => 4)) ∉ (configurationLP singleValue).dualFeasible := by
  intro h
  have hEmpty := ((mem_dualFeasible_iff _ _ _).mp h).2.2 () ∅
  norm_num [singleValue] at hEmpty

example : ((fun _ => -1), (fun _ => 0)) ∉
    (configurationLP (fun (_ : Unit) (_ : Finset Unit) => -4)).dualFeasible := by
  intro h
  have hu := ((mem_dualFeasible_iff _ _ _).mp h).1 ()
  norm_num at hu

example : ((fun _ => 6), (fun _ => -1)) ∉ (configurationLP singleValue).dualFeasible := by
  intro h
  have hp := ((mem_dualFeasible_iff _ _ _).mp h).2.1 ()
  norm_num at hp

-- At price two the allocated item ties with the empty bundle, so it is demanded.
example : IsWalrasian singleValue (fun _ => {()}) (fun _ => 2) where
  disjoint := by
    intro i _ k _ hik
    exact (hik (Subsingleton.elim i k)).elim
  price_nonneg := fun _ => by norm_num
  demand := by
    intro i S
    have hS : S ∈ (univ : Finset (Finset Unit)) := mem_univ _
    rw [allUnitBundles] at hS
    simp only [mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl <;> norm_num [singleValue]
  unallocated_price_eq_zero := by
    rintro ⟨⟩ hj
    exact (hj () (mem_singleton_self ())).elim

example : ¬ IsWalrasian singleValue (fun _ => {()}) (fun _ => 3) := by
  intro h
  have hd := h.demand () ∅
  norm_num [singleValue] at hd

example : ¬ IsWalrasian singleValue (fun _ => {()}) (fun _ => -1) := by
  intro h
  have hp := h.price_nonneg ()
  norm_num at hp

-- At price three the bidder demands the empty bundle; the unallocated item must still be free.
example : ¬ IsWalrasian singleValue (fun _ => ∅) (fun _ => 3) := by
  intro h
  have hclear := h.unallocated_price_eq_zero () (fun _ => notMem_empty ())
  norm_num at hclear

example : ¬ IsWalrasian (fun (_ : Bool) (_ : Finset Unit) => 0) (fun _ => {()}) (fun _ => 0) := by
  intro h
  have hdisj := h.disjoint (show false ∈ (Set.univ : Set Bool) from Set.mem_univ _)
    (show true ∈ (Set.univ : Set Bool) from Set.mem_univ _) Bool.false_ne_true
  exact (Finset.disjoint_left.mp hdisj) (mem_singleton_self ()) (mem_singleton_self ())

-- With no items, the empty bundle still has an independent objective coefficient.
example : (configurationLP (fun (_ : Unit) (_ : Finset (Fin 0)) => -3)).primalObjective
    (fun _ _ => 1) = VCG.welfare (fun (_ _ : Unit) => -3) () := by
  rw [primalObjective_eq_welfare]
  congr 1
  funext i a
  norm_num [Finset.univ_unique]

-- A client can apply market clearing without inspecting the implementation of the predicate.
example (v : Fin 0 → Finset Unit → ℝ) (A : Fin 0 → Finset Unit) (p : Unit → ℝ)
    (h : IsWalrasian v A p) : p () = 0 :=
  h.unallocated_price_eq_zero () (fun i => Fin.elim0 i)

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
