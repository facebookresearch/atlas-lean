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

A two-gene network has gene zero copy gene one, which retains its level. Tests check
essential inputs, regulator tokens, allowed and blocked firing, and the theorem's
marking invariants and reachability correspondences.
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
  | some _ =>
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

private def pairState (x y : Bool) : State 2 := fun i => if i = 0 then x else y

private def copying : Regulation 2 := fun _ a => a 1

private noncomputable def copySuccessors (a : State 2) : List (State 2) := by
  classical
  exact [updateGene copying a 0, updateGene copying a 1].dedup

private theorem copySuccessors_nodup (a : State 2) : (copySuccessors a).Nodup := by
  classical
  exact List.nodup_dedup _

private theorem copySuccessors_correct (a b : State 2) :
    b ∈ copySuccessors a ↔ (stateGraph copying).Adj a b := by
  classical
  simp only [copySuccessors, List.mem_dedup, List.mem_cons, List.not_mem_nil, or_false, stateGraph]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rintro ⟨i, rfl⟩
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp

private theorem copying_regulators : regulators copying 0 = {1} := by
  classical
  ext j
  by_cases hj : j = 1
  · subst j
    simp only [regulators, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, iff_true]
    exact ⟨pairState false false, by simp [copying, pairState]⟩
  · have hj0 : j = 0 := by omega
    subst j
    simp only [regulators, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha⟩
      exact (ha (by simp [copying])).elim
    · intro h
      exact (hj h).elim

example : (1 : Fin 2) ∈ regulators copying 0 ∧ (0 : Fin 2) ∉ regulators copying 0 := by
  rw [copying_regulators]
  decide

private def copyTransition : LocalTransition copying := ⟨0, fun _ => true, false⟩

private theorem copyTransition_output : transitionOutput copying copyTransition = true := by
  classical
  simp [transitionOutput, copying, inputState, copyTransition, copying_regulators]

private theorem copyTransition_valid : ValidTransition copying copyTransition := by
  refine ⟨by rw [copyTransition_output]; decide, ?_⟩
  simp [copyTransition, copying_regulators]

example : preset copying copyTransition (0, false) = 1 ∧
    preset copying copyTransition (0, true) = 0 ∧
    preset copying copyTransition (1, true) = 1 ∧
    preset copying copyTransition (1, false) = 0 ∧
    postset copying copyTransition (0, true) = 1 ∧
    postset copying copyTransition (0, false) = 0 ∧
    postset copying copyTransition (1, true) = 1 ∧
    postset copying copyTransition (1, false) = 0 := by
  classical
  simp only [preset, postset, copyTransition_output]
  simp [copyTransition, copying_regulators]

private def fixRegulator : Perturbation 2 := fun i => if i = 1 then some true else none

private def fixCopied : Perturbation 2 := fun i => if i = 0 then some false else none

private theorem copy_update : updateGene copying (pairState false true) 0 =
    pairState true true := by
  funext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> simp [updateGene, copying, pairState]

private theorem copy_fires : Fires copying fixRegulator copyTransition
    (encode (pairState false true)) (encode (pairState true true)) := by
  classical
  refine ⟨copyTransition_valid, ?_, ?_, ?_⟩
  · rintro ⟨i, c⟩ b hp hpost
    have hi : i = 1 := by
      by_contra hn
      simp [fixRegulator, hn] at hp
    subst i
    have hb : b = true := by simpa [fixRegulator] using hp.symm
    subst b
    cases c <;> simp [postset, copyTransition, copying_regulators] at hpost ⊢
  · rintro ⟨i, b⟩
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> cases b <;>
      simp [preset, copyTransition, copying_regulators, encode, pairState]
  · funext p
    obtain ⟨i, b⟩ := p
    have hi : i = 0 ∨ i = 1 := by omega
    simp only [preset, postset, copyTransition_output]
    rcases hi with rfl | rfl <;> cases b <;>
      simp [copyTransition, copying_regulators, encode, pairState]

example : Fires copying fixRegulator copyTransition (encode (pairState false true))
    (encode (updateGene copying (pairState false true) 0)) := by
  rw [copy_update]
  exact copy_fires

private theorem copy_step : petriStep copying fixRegulator (encode (pairState false true))
    (encode (pairState true true)) := ⟨copyTransition, copy_fires⟩

example (m : Marking 2) : ¬ Fires copying fixCopied copyTransition
    (encode (pairState false true)) m := by
  intro h
  have hb := h.2.1 (0, true) false (by simp [fixCopied])
    (by simp only [postset, copyTransition_output]; simp [copyTransition])
  cases hb

private def copyInitial : Finset (State 2) := {pairState false true}

private theorem copy_initial_mem : pairState false true ∈
    perturbedInitial fixRegulator copyInitial := by
  classical
  have hw : overwrite fixRegulator (pairState false true) = pairState false true := by
    funext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp [overwrite, fixRegulator, pairState]
  simp [perturbedInitial, copyInitial, hw]

example : Complementary (encode (overwrite fixRegulator (pairState false false))) ∧
    FixedMarking fixRegulator (encode (overwrite fixRegulator (pairState false false))) := by
  obtain ⟨_, _, hs⟩ := minimalPerturbation_spec
  exact (hs 2 copying copySuccessors copySuccessors_nodup copySuccessors_correct
    copyInitial copyInitial).2.2.2.2.2.2.2.2.1 fixRegulator (pairState false false)

example : Complementary (encode (pairState true true)) ∧
    FixedMarking fixRegulator (encode (pairState true true)) := by
  obtain ⟨_, _, hs⟩ := minimalPerturbation_spec
  exact (hs 2 copying copySuccessors copySuccessors_nodup copySuccessors_correct
    copyInitial copyInitial).2.2.2.2.2.2.2.2.2.1 fixRegulator (pairState false true)
      (encode (pairState true true)) copy_initial_mem (.single copy_step)

example : ∃ b, Relation.ReflTransGen (perturbedGraph copying fixRegulator).Adj
    (pairState false true) b ∧ encode (pairState true true) = encode b := by
  obtain ⟨_, _, hs⟩ := minimalPerturbation_spec
  exact ((hs 2 copying copySuccessors copySuccessors_nodup copySuccessors_correct
    copyInitial copyInitial).2.2.2.2.2.2.2.2.2.2.1 fixRegulator (pairState false true)
      (encode (pairState true true)) copy_initial_mem).mp (.single copy_step)

example (goal : Goal) : TargetReachable copying fixRegulator copyInitial
    (targetStates copyInitial goal) := by
  classical
  obtain ⟨_, _, hs⟩ := minimalPerturbation_spec
  apply ((hs 2 copying copySuccessors copySuccessors_nodup copySuccessors_correct
    copyInitial copyInitial).2.2.2.2.2.2.2.2.2.2.2 fixRegulator goal).mpr
  refine ⟨pairState false true, copy_initial_mem, ?_⟩
  cases goal with
  | enforce =>
    exact ⟨pairState true true, by simp [targetStates, copyInitial, pairState, funext_iff],
      .single copy_step⟩
  | avoid => exact ⟨pairState false true, by simp [targetStates, copyInitial], .refl⟩

end DomainsTest.Biology.Dynamics.MinimalPhenotypePerturbation
