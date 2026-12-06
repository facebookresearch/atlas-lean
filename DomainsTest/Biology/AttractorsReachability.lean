/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.AttractorsReachability
import Mathlib.Data.Fintype.EquivFin

/-!
# Tests for attractors via reachability

Tests all three claims on the graph with edges `0 → 1`, `1 → 2`, `2 → 1`, and `3 → 0`.
The cycle `{1, 2}` is an attractor, while `0` and `3` are transient predecessors.

Source: A. Garg, A. Di Cara, I. Xenarios, L. Mendoza, G. De Micheli,
"Synchronous versus asynchronous modeling of gene regulatory networks",
Bioinformatics 24(17) (2008), 1917–1925, Definitions 1–6 and Theorems 1–2,
https://doi.org/10.1093/bioinformatics/btn336.
-/

namespace DomainsTest.Biology.AttractorsReachability

open WantedExt.Biology.AttractorsReachabilityWanted

private def step (a b : Fin 4) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 0)

private def cycle : Set (Fin 4) := {j | j = 1 ∨ j = 2}

private lemma from_one (j : Fin 4) :
    j ∈ forwardReachable step 1 ↔ j = 1 ∨ j = 2 := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hedge ih =>
      rcases ih with rfl | rfl
      · exact Or.inr (by simpa [step] using hedge)
      · exact Or.inl (by simpa [step] using hedge)
  · rintro (rfl | rfl)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by unfold step; decide)

private lemma one_returns : forwardReachable step 1 ⊆ backwardReachable step 1 := by
  intro j hj
  rcases (from_one j).mp hj with rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (by unfold step; decide)

private lemma cycle_attractor : IsAttractor step cycle := by
  rcases (attractors_via_reachability (Fin 4) step 1).1.mpr one_returns with ⟨A, hA, hi⟩
  have hAeq := ((attractors_via_reachability (Fin 4) step 1).2.2 A hA hi).1
  have hcycle : forwardReachable step 1 = cycle := Set.ext from_one
  simpa only [hAeq, hcycle] using hA

example : IsAttractor step cycle ∧ (1 : Fin 4) ∈ cycle ∧ (2 : Fin 4) ∈ cycle :=
  ⟨cycle_attractor, Or.inl rfl, Or.inr rfl⟩

example : forwardReachable step 1 ⊆ backwardReachable step 1 :=
  (attractors_via_reachability (Fin 4) step 1).1.mp
    ⟨cycle, cycle_attractor, Or.inl rfl⟩

private lemma one_not_zero : (0 : Fin 4) ∉ forwardReachable step 1 := by
  intro h
  exact (by decide : ¬ ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 2)) ((from_one 0).mp h)

private lemma zero_transient : IsTransient step 0 := by
  intro h
  have hsub := (attractors_via_reachability (Fin 4) step 0).1.mp h
  exact one_not_zero (hsub (Relation.ReflTransGen.single (by unfold step; decide : step 0 1)))

example : IsTransient step 0 ∧ IsTransient step 3 :=
  ⟨zero_transient, (attractors_via_reachability (Fin 4) step 0).2.1
    zero_transient 3 (Relation.ReflTransGen.single (by unfold step; decide))⟩

example (A : Set (Fin 4)) (hA : IsAttractor step A) (hi : (1 : Fin 4) ∈ A) :
    A = cycle := by
  have hAeq := ((attractors_via_reachability (Fin 4) step 1).2.2 A hA hi).1
  exact hAeq.trans (Set.ext from_one)

/-- In the four-state graph, both predecessors outside the cycle are transient. -/
public theorem exterior_predecessors_transient :
    let r : Fin 4 → Fin 4 → Prop := fun a b =>
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 0)
    IsTransient r 0 ∧ IsTransient r 3 := by
  change IsTransient step 0 ∧ IsTransient step 3
  have h := ((attractors_via_reachability (Fin 4) step 1).2.2
    cycle cycle_attractor (Or.inl rfl)).2
  refine ⟨h 0 ⟨Relation.ReflTransGen.single (by unfold step; decide), one_not_zero⟩,
    h 3 ⟨Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (by unfold step; decide : step 3 0))
      (Relation.ReflTransGen.single (by unfold step; decide : step 0 1)), ?_⟩⟩
  intro h3
  exact (by decide : ¬ ((3 : Fin 4) = 1 ∨ (3 : Fin 4) = 2)) ((from_one 3).mp h3)

end DomainsTest.Biology.AttractorsReachability
