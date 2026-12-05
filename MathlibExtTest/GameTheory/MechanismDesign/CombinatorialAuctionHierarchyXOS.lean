/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionHierarchyXOS
import Mathlib.Tactic.NormNum

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

open Finset

/-- Subadditivity also covers overlapping bundles, including a bundle with itself. -/
example {M : Type*} [DecidableEq M] {v : Finset M → ℝ} (h : IsXOS v) (S : Finset M) :
    v S ≤ v S + v S := by
  simpa using h.subadditive S S

/-! ### Unit demand on two goods -/

private def unitDemand (S : Finset Bool) : ℝ := if S = ∅ then 0 else 1

private def clause (b : Bool) : Bool → ℝ := fun c => if c = b then 1 else 0

private theorem allBundles (S : Finset Bool) :
    S ∈ ({∅, {true}, {false}, {true, false}} : Finset (Finset Bool)) := by
  revert S; decide

/-- Unit demand on two goods is the maximum of the two single-good clauses, so it is XOS by
the finite-family characterization, without the diminishing-marginals route. -/
example : IsXOS unitDemand := by
  classical
  refine isXOS_iff_eq_sup'.2 ⟨{clause true, clause false}, insert_nonempty _ _, ?_, ?_⟩
  · intro w hw j
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp only [clause] <;> split_ifs <;> norm_num
  · intro S
    have hS := allBundles S
    simp only [mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl <;>
      simp [sup'_insert, unitDemand, clause]

/-- Unit demand on two goods has diminishing marginal values, checked bundle by bundle. -/
private theorem unitDemand_diminishing (S T : Finset Bool) (j : Bool) (hST : S ⊆ T)
    (_hjT : j ∉ T) : unitDemand (insert j T) - unitDemand T ≤
      unitDemand (insert j S) - unitDemand S := by
  by_cases hS : S = ∅
  · subst hS
    by_cases hT : T = ∅ <;> simp [unitDemand, hT]
  · have hT : T ≠ ∅ := fun h => hS (subset_empty.1 (h ▸ hST))
    simp [unitDemand, hS, hT]

/-- The diminishing-marginals route reaches the same conclusion, and the value of both goods
is at most the sum of the single-good values. -/
example : unitDemand {true, false} ≤ unitDemand {true} + unitDemand {false} := by
  have h : IsXOS unitDemand :=
    isXOS_of_diminishing_marginal (by simp [unitDemand])
      (fun S T hST => by
        by_cases hS : S = ∅
        · by_cases hT : T = ∅ <;> simp [unitDemand, hS, hT]
        · have hT : T ≠ ∅ := fun h => hS (subset_empty.1 (h ▸ hST))
          simp [unitDemand, hS, hT])
      unitDemand_diminishing
  simpa using h.subadditive {true} {false}

/-! ### Gap probes: each hypothesis of `isXOS_of_diminishing_marginal` is needed -/

/-- Dropping monotonicity: on one good, a negative singleton value is normalized and has
diminishing marginal values (vacuously, there is only one good), but is not XOS. -/
example :
    let v : Finset Unit → ℝ := fun S => if S = ∅ then 0 else -1
    v ∅ = 0 ∧
      (∀ S T : Finset Unit, ∀ j, S ⊆ T → j ∉ T → v (insert j T) - v T ≤ v (insert j S) - v S) ∧
      ¬ IsXOS v := by
  intro v
  refine ⟨by simp [v], fun S T j hST hjT => ?_, fun h => ?_⟩
  · have hT : T = ∅ := eq_empty_of_forall_notMem fun k hk => hjT (Subsingleton.elim k j ▸ hk)
    have hS : S = ∅ := subset_empty.1 (hT ▸ hST)
    simp [hS, hT]
  · have := h.monotone (empty_subset ({()} : Finset Unit))
    norm_num [v] at this

/-- Dropping normalization: a positive constant is monotone and has diminishing marginal
values, but is not XOS. -/
example :
    let v : Finset Unit → ℝ := fun _ => 1
    Monotone v ∧
      (∀ S T : Finset Unit, ∀ j, S ⊆ T → j ∉ T → v (insert j T) - v T ≤ v (insert j S) - v S) ∧
      ¬ IsXOS v := by
  intro v
  refine ⟨fun _ _ _ => le_rfl, fun _ _ _ _ _ => by simp [v], fun h => ?_⟩
  have := h.map_empty
  norm_num [v] at this

private def pairOnly (S : Finset Bool) : ℝ := if S = {true, false} then 1 else 0

private theorem pair_ne_singleton (b : Bool) : ({b} : Finset Bool) ≠ {true, false} := by
  cases b <;> decide

/-- Dropping diminishing marginal values: value only for both goods together is normalized and
monotone, but the second good adds more to `{true}` than to `∅`, and the valuation is not
subadditive, so not XOS. -/
example :
    pairOnly ∅ = 0 ∧ Monotone pairOnly ∧
      pairOnly (insert false {true}) - pairOnly {true} >
        pairOnly (insert false ∅) - pairOnly ∅ ∧
      ¬ IsXOS pairOnly := by
  have e : ({true} : Finset Bool) ∪ {false} = {true, false} := by decide
  have ins : (insert false {true} : Finset Bool) = {true, false} := by decide
  have e0 : (∅ : Finset Bool) ≠ {true, false} := by decide
  refine ⟨by simp [pairOnly, e0], fun S T hST => ?_, ?_, fun h => ?_⟩
  · by_cases hS : S = {true, false}
    · have hT : T = {true, false} := by
        have hS' := allBundles T
        simp only [mem_insert, mem_singleton] at hS'
        subst hS
        rcases hS' with rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; revert hST; decide)
      simp [pairOnly, hS, hT]
    · simp only [pairOnly, hS, ↓reduceIte]
      split_ifs <;> norm_num
  · simp [pairOnly, ins, e0, pair_ne_singleton]
  · have := h.subadditive {true} {false}
    rw [e] at this
    simp [pairOnly, pair_ne_singleton] at this
    norm_num at this

#print axioms IsXOS.map_empty
#print axioms IsXOS.monotone
#print axioms isXOS_iff_eq_sup'
#print axioms isXOS_of_diminishing_marginal
#print axioms IsXOS.subadditive

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
