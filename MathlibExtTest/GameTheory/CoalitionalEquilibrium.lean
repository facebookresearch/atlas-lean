/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CoalitionalEquilibrium
import Mathlib.Tactic.NormNum

namespace MathlibExt.GameTheory

private def bothFalse : Bool → Bool := fun _ => false
private def bothTrue : Bool → Bool := fun _ => true

-- Costs are (1, 1) at (false, false), (2, 2) at each mixed profile, and (0, m) at (true, true).
private def pairCost (m : ℝ) (i : Bool) (t : Bool → Bool) : ℝ :=
  if t false = t true then
    if t false then (if i then m else 0) else 1
  else 2

private theorem tied_strong : IsStrongEquilibrium (pairCost 1) bothFalse := by
  apply isStrongEquilibrium_iff_exists_cost_le.mpr
  intro C hC t hagree
  by_cases htrue : true ∈ C
  · refine ⟨true, htrue, ?_⟩
    cases h₀ : t false <;> cases h₁ : t true <;> norm_num [pairCost, bothFalse, h₀, h₁]
  · obtain ⟨i, hi⟩ := hC
    cases i with
    | false =>
      refine ⟨false, hi, ?_⟩
      have ht : t true = false := hagree true htrue
      cases h₀ : t false <;> norm_num [pairCost, bothFalse, h₀, ht]
    | true => exact (htrue hi).elim

-- The grand coalition can improve the first player's cost from 1 to 0, leaving the second's at 1.
example : ¬ IsStrongNashEquilibrium (pairCost 1) bothFalse := by
  intro h
  have hEq := isStrongNashEquilibrium_iff_cost_eq.mp h Set.univ bothTrue
    (fun _ hi => (hi (Set.mem_univ _)).elim)
    (fun i _ => by cases i <;> norm_num [pairCost, bothFalse, bothTrue])
    false (Set.mem_univ _)
  norm_num [pairCost, bothFalse, bothTrue] at hEq

-- At (true, true) with m = 0, both costs are zero, and all alternatives have nonnegative costs.
private theorem zeroCost_strongNash : IsStrongNashEquilibrium (pairCost 0) bothTrue := by
  apply isStrongNashEquilibrium_iff_cost_eq.mpr
  intro C t _ hweak i hi
  apply le_antisymm (hweak i hi)
  cases i <;> cases h₀ : t false <;> cases h₁ : t true <;>
    norm_num [pairCost, bothFalse, bothTrue, h₀, h₁]

-- From (false, false) a singleton can only tie or raise its cost, regardless of m.
private theorem one_resilient (m : ℝ) : IsKResilient 1 (pairCost m) bothFalse := by
  apply isKResilient_iff_exists_cost_le.mpr
  intro C hC hcard t hagree
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hcard hC.card_pos)
  refine ⟨i, Finset.mem_singleton_self i, ?_⟩
  cases i with
  | false =>
    have ht : t true = false := hagree true (by simp)
    cases h₀ : t false <;> norm_num [pairCost, bothFalse, h₀, ht]
  | true =>
    have ht : t false = false := hagree false (by simp)
    cases h₁ : t true <;> norm_num [pairCost, bothFalse, ht, h₁]

-- With m = 0 the pair can switch to (true, true) and both lower costs from 1 to 0.
example : ¬ IsKResilient 2 (pairCost 0) bothFalse := by
  intro h
  let C : Finset Bool := {false, true}
  have hC (i : Bool) : i ∈ C := by cases i <;> decide
  obtain ⟨i, _, hcost⟩ := isKResilient_iff_exists_cost_le.mp h C ⟨false, hC false⟩
    (by decide) bothTrue (fun i hi => (hi (hC i)).elim)
  cases i <;> norm_num [pairCost, bothFalse, bothTrue] at hcost

-- At (false, true), player true can improve from 2 to 1, but the bound zero admits no coalition.
example : IsKResilient 0 (pairCost 0) id ∧ ¬ IsKResilient 1 (pairCost 0) id := by
  constructor
  · apply isKResilient_iff_exists_cost_le.mpr
    intro C hC hcard
    exact (not_lt_of_ge hcard hC.card_pos).elim
  · intro h
    obtain ⟨i, hi, hcost⟩ := isKResilient_iff_exists_cost_le.mp h {true}
      (Finset.singleton_nonempty _) (by simp) bothFalse (by intro i hi; cases i <;> simp_all [bothFalse])
    obtain rfl := Finset.mem_singleton.mp hi
    norm_num [pairCost, bothFalse] at hcost

-- All players must switch from false to true before any cost falls from 1 to 0.
private noncomputable def unanimityCost (_ : ℕ) (t : ℕ → Bool) : ℝ := by
  classical
  exact if ∀ i, t i = true then 0 else 1

example (k : ℕ) : IsKResilient k unanimityCost (fun _ => false) := by
  classical
  apply isKResilient_iff_exists_cost_le.mpr
  intro C hC _ t hagree
  obtain ⟨i, hi⟩ := hC
  obtain ⟨j, hj⟩ := C.exists_notMem
  have ht : ¬ ∀ n, t n = true := fun h => Bool.noConfusion ((hagree j hj).symm.trans (h j))
  exact ⟨i, hi, by simp [unanimityCost, ht]⟩

example : ¬ IsStrongEquilibrium unanimityCost (fun _ => false) := by
  classical
  intro h
  have hbase : ¬ ∀ n : ℕ, (false : Bool) = true := fun h => Bool.noConfusion (h 0)
  obtain ⟨i, _, hcost⟩ := isStrongEquilibrium_iff_exists_cost_le.mp h Set.univ
    ⟨0, Set.mem_univ _⟩ (fun _ => true) (fun _ hi => (hi (Set.mem_univ _)).elim)
  norm_num [unanimityCost, hbase] at hcost

-- Public API clients for the implications and both existing formulations of pure Nash.
example (k : ℕ) : IsKResilient k (pairCost 1) bothFalse := tied_strong.isKResilient k

example (k : ℕ) : IsKResilient k (pairCost 0) bothTrue :=
  zeroCost_strongNash.isStrongEquilibrium.isKResilient k

example : IsKResilient 0 (pairCost 1) bothFalse := (one_resilient 1).of_le (by decide)

example : IsKResilient 2 (pairCost 1) bothFalse := by
  have h := isStrongEquilibrium_iff_isKResilient_card.mp tied_strong
  simpa only [Fintype.card_bool] using h

example : PotentialGame.IsPureNash (pairCost 1) bothFalse := tied_strong.isPureNash

example : PotentialGame.IsPureNash (pairCost 0) bothTrue := zeroCost_strongNash.isPureNash

example : PotentialGame.IsPureNash (pairCost 0) bothFalse :=
  isKResilient_one_iff_isPureNash.mp (one_resilient 0)

example : (StrategicGame.ofCost (pairCost 0) (fun _ => ⟨false⟩)).IsNash bothFalse := by
  refine (isKResilient_one_cost_iff_isNash _).mp ?_
  rw [StrategicGame.cost_ofCost]
  exact one_resilient 0

end MathlibExt.GameTheory
