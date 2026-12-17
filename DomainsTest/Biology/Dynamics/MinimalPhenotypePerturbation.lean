/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.MinimalPhenotypePerturbation

/-!
# Tests for minimal phenotype perturbations

A one-gene network negates its own level. Repression enforces the initial phenotype,
activation avoids it, and the unperturbed network satisfies neither goal. The theorem's
minimum-or-none conclusion is exercised at budgets zero and one for both goals.
-/

namespace DomainsTest.Biology.Dynamics.MinimalPhenotypePerturbation

open WantedExt.Biology.MinimalPhenotypePerturbationWanted

private def level (b : Bool) : State 1 := fun _ => b

private def toggle : Regulation 1 := fun i a => !(a i)

private def successors (a : State 1) : List (State 1) := [fun i => !(a i)]

private def initial : Finset (State 1) := {level false}

private def phenotype : Finset (State 1) := {level false}

private def fixed (b : Bool) : Perturbation 1 := fun _ => some b

private def free : Perturbation 1 := fun _ => none

private theorem overwrite_fixed (b : Bool) :
    overwrite (fixed b) (level false) = level b := rfl

private theorem overwrite_free : overwrite free (level false) = level false := rfl

private theorem successors_correct (a b : State 1) :
    b ∈ successors a ↔ (stateGraph toggle).Adj a b := by
  constructor
  · intro h
    obtain rfl := List.mem_singleton.mp h
    refine ⟨0, ?_⟩
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [updateGene, toggle]
  · rintro ⟨i, rfl⟩
    apply List.mem_singleton.mpr
    funext j
    have hj : j = i := Subsingleton.elim _ _
    subst j
    simp [updateGene, toggle]

private theorem fixed_path (b : Bool) (t : ℕ) (path : ℕ → State 1)
    (hp : Trajectory toggle (fixed b) initial t path) (i : ℕ) (hi : i ≤ t) :
    path i = level b := by
  have h0 : path 0 = level b := by
    simpa [perturbedInitial, initial, overwrite_fixed] using hp.1
  cases i with
  | zero => exact h0
  | succ i =>
    obtain ⟨j, hj⟩ := hp.2 i (Nat.lt_of_succ_le hi)
    rw [← hj]
    funext k
    have hk : k = j := Subsingleton.elim _ _
    subst k
    simp [updateGene, perturbedRegulation, fixed, level]

example : perturbationSize (fixed false) = 1 ∧ perturbationSize (fixed true) = 1 := by
  simp [perturbationSize, fixed]

private theorem fixed_enforces : Enforces toggle (fixed false) initial phenotype := by
  intro t path hp i hi
  simpa [phenotype] using fixed_path false t path hp i hi

private theorem fixed_avoids : Avoids toggle (fixed true) initial phenotype := by
  intro t path hp i hi
  rw [fixed_path true t path hp i hi]
  simp [phenotype, level, funext_iff]

private theorem free_fails_enforcement : ¬ Enforces toggle free initial phenotype := by
  intro h
  let path : ℕ → State 1 := fun i => if i = 0 then level false else level true
  have hp : Trajectory toggle free initial 1 path := by
    refine ⟨?_, ?_⟩
    · simp [path, perturbedInitial, initial, overwrite_free]
    · intro i hi
      have hi0 : i = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ hi)
      subst i
      refine ⟨0, ?_⟩
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp [updateGene, perturbedRegulation, toggle, free, path, level]
  have hb := h 1 path hp 1 (Nat.le_refl 1)
  simp [path, phenotype, level, funext_iff] at hb

private theorem free_fails_avoidance : ¬ Avoids toggle free initial phenotype := by
  intro h
  have hp : Trajectory toggle free initial 0 (fun _ => level false) := by
    simp [Trajectory, perturbedInitial, initial, overwrite_free]
  exact h 0 (fun _ => level false) hp 0 (Nat.le_refl 0) (by simp [phenotype])

example : ¬ Successful toggle free initial phenotype .enforce ∧
    ¬ Successful toggle free initial phenotype .avoid := by
  exact ⟨free_fails_enforcement, free_fails_avoidance⟩

private theorem minimum_spec (k : ℕ) (goal : Goal) :
    MinimumOrNone toggle initial phenotype goal k
      (search successors initial phenotype goal k).result := by
  obtain ⟨_, _, hs⟩ := minimalPerturbation_spec
  exact ((hs 1 toggle successors (by intro a; simp [successors]) successors_correct
    initial phenotype).2.2.2.2.2.1 k goal).1

private theorem free_fails (goal : Goal) : ¬ Successful toggle free initial phenotype goal := by
  cases goal with
  | enforce => exact free_fails_enforcement
  | avoid => exact free_fails_avoidance

private theorem zero_size (P : Perturbation 1) (h : perturbationSize P = 0) : P = free := by
  cases h0 : P 0 with
  | none =>
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact h0
  | some b =>
    have hi : (0 : Fin 1) ∈ Finset.univ.filter (fun i => (P i).isSome) := by simp [h0]
    have hc : 0 < perturbationSize P := Finset.card_pos.mpr ⟨0, hi⟩
    omega

example (goal : Goal) : (search successors initial phenotype goal 0).result = none := by
  have hm := minimum_spec 0 goal
  cases hr : (search successors initial phenotype goal 0).result with
  | none => rfl
  | some P =>
    rw [hr] at hm
    have hp := zero_size P (Nat.le_zero.mp hm.1)
    exact False.elim (free_fails goal (hp ▸ hm.2.1))

private theorem some_result (goal : Goal) (b : Bool)
    (hb : Successful toggle (fixed b) initial phenotype goal) :
    ∃ P, (search successors initial phenotype goal 1).result = some P ∧
      perturbationSize P = 1 ∧ Successful toggle P initial phenotype goal := by
  have hm := minimum_spec 1 goal
  cases hr : (search successors initial phenotype goal 1).result with
  | none =>
    rw [hr] at hm
    exact False.elim (hm (fixed b) (by simp [perturbationSize, fixed]) hb)
  | some P =>
    rw [hr] at hm
    have hp : perturbationSize P = 1 := by
      by_contra hn
      have hz : perturbationSize P = 0 := by have := hm.1; omega
      have heq := zero_size P hz
      exact free_fails goal (heq ▸ hm.2.1)
    exact ⟨P, rfl, hp, hm.2.1⟩

example : ∃ P, (search successors initial phenotype .enforce 1).result = some P ∧
    perturbationSize P = 1 ∧ Enforces toggle P initial phenotype :=
  some_result .enforce false fixed_enforces

example : ∃ P, (search successors initial phenotype .avoid 1).result = some P ∧
    perturbationSize P = 1 ∧ Avoids toggle P initial phenotype :=
  some_result .avoid true fixed_avoids

example : (Enforces toggle (fixed false) initial phenotype ↔
    ¬ TargetReachable toggle (fixed false) initial (targetStates phenotype .enforce)) ∧
    (Avoids toggle (fixed true) initial phenotype ↔
      ¬ TargetReachable toggle (fixed true) initial phenotype) := by
  obtain ⟨_, _, hs⟩ := minimalPerturbation_spec
  have h := (hs 1 toggle successors (by intro a; simp [successors]) successors_correct
    initial phenotype).2.2.1
  exact ⟨(h (fixed false)).1 (by simp [initial, phenotype]), (h (fixed true)).2⟩

end DomainsTest.Biology.Dynamics.MinimalPhenotypePerturbation
