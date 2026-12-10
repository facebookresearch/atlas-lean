/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.SimpleGraph.Star
import MathlibExt.Combinatorics.SimpleGraph.MajorityDynamics

/-!
# Client tests for asynchronous majority dynamics

On the three-vertex star, a center holding opinion 1 can win over both leaves, with the two leaves updating first. With
one leaf holding opinion 1, the center sees a tie and cannot switch. The edgeless
graph gives a counterexample to the conclusion without the non-forbidden hypothesis.
-/

open Finset
open SimpleGraph SimpleGraph.MajorityDynamics

-- Client proofs stay private to the test module.
set_option linter.privateModule false

namespace MathlibExtTest.MajorityDynamics

private abbrev star : SimpleGraph (Fin 3) := starGraph 0

set_option maxHeartbeats 200000 in
-- Bound the concrete client proof.
private theorem star_not_forbidden : ¬ Forbidden star := by
  intro hf
  obtain h | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ := (forbidden_iff star).mp hf
  · exact h 0 1 (by decide)
  · exact (by decide : ¬ star.Adj 1 2) (h (Set.mem_univ 1) (Set.mem_univ 2) (by decide))
  all_goals exact (by decide : ¬ Fintype.card (Fin 3) % 2 = 0) h

set_option maxHeartbeats 200000 in
-- Bound the concrete client proof.
private theorem star_minorities_succeed : MinorityBecomesMajority star :=
  minorityBecomesMajority_of_not_forbidden star star_not_forbidden

set_option maxHeartbeats 200000 in
-- Bound the concrete client proof.
private theorem star_two_steps : MinorityBecomesMajority star := by
  have h₁ : Update star {0} {0, 1} := by
    apply (update_iff star _ _).mpr
    exact Or.inl ⟨1, by decide, by decide, by decide⟩
  have h₂ : Update star {0, 1} univ := by
    apply (update_iff star _ _).mpr
    exact Or.inl ⟨2, by decide, by decide, by decide⟩
  apply (minorityBecomesMajority_iff star).mpr
  refine ⟨{0}, univ, by decide, (Relation.ReflTransGen.single h₁).tail h₂, ?_, by decide⟩
  apply (stable_iff star _).mpr
  decide

set_option maxHeartbeats 200000 in
-- Bound the concrete client proof.
private theorem star_erase_leaf : Update star {1} ∅ := by
  apply (update_iff star _ _).mpr
  exact Or.inr ⟨1, by decide, by decide, by decide⟩

set_option maxHeartbeats 200000 in
-- Bound the concrete client proof.
private theorem star_tied_center_cannot_switch : ¬ Update star {1} {0, 1} := by
  rw [update_iff]
  decide

set_option maxHeartbeats 200000 in
-- Bound the concrete client proof.
private theorem star_single_leaf_unstable : ¬ Stable star {1} := by
  rw [stable_iff]
  decide

private abbrev singleEdge : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun v w => v = 0 ∧ w = 1

private instance : DecidableRel singleEdge.Adj :=
  inferInstanceAs (DecidableRel fun v w : Fin 4 => v ≠ w ∧ (v = 0 ∧ w = 1 ∨ w = 0 ∧ v = 1))

set_option maxHeartbeats 200000 in
-- Bound the concrete client proof.
private theorem single_edge_reaches_half : MinorityBecomesMajority singleEdge := by
  let G := singleEdge
  have h : Update G {0} {0, 1} := by
    apply (update_iff G _ _).mpr
    exact Or.inl ⟨1, by decide, by decide, by decide⟩
  apply (minorityBecomesMajority_iff G).mpr
  refine ⟨{0}, {0, 1}, by decide, .single h, (stable_iff G _).mpr ?_, by decide⟩
  decide

set_option maxHeartbeats 200000 in
-- Bound the concrete client proof.
private theorem edgeless_forbidden : Forbidden (⊥ : SimpleGraph (Fin 4)) :=
  (forbidden_iff _).mpr (Or.inl fun _ _ ↦ id)

set_option maxHeartbeats 200000 in
-- Bound the reachability counterexample proof.
/-- The edgeless graph on four vertices gives a counterexample to the unconditional claim. -/
private theorem edgeless_minority_cannot_succeed : ¬ MinorityBecomesMajority (⊥ : SimpleGraph (Fin 4)) := by
  have noUpdate (s t : Finset (Fin 4)) : ¬ Update (⊥ : SimpleGraph (Fin 4)) s t := by
    simp [update_iff, SimpleGraph.degree]
  intro h
  obtain ⟨s, t, hs, hr, _, ht⟩ := (minorityBecomesMajority_iff _).mp h
  cases hr with
  | refl => exact (not_lt_of_ge ht) hs
  | tail _ hstep => exact noUpdate _ _ hstep

end MathlibExtTest.MajorityDynamics
