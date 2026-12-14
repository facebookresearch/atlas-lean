/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.Hybrid.ExecutionRelaxation

open ControlTheory.Hybrid

private abbrev Point := EuclideanSpace ℝ (Fin 1)

private def withGuard (g : Set Point) : ClosedInvariantAutomaton Bool Unit 1 where
  initial := {(false, 0)}
  invariant _ := Set.univ
  flow _ _ := Set.univ
  source _ := false
  target _ := true
  guard _ := g
  reset _ _ := Set.univ

private theorem relaxGuard {g g' : Set Point} (h : g ⊆ g') :
    (withGuard g).IsExecutionRelaxation (withGuard g') where
  initial_subset := fun ⦃_⦄ h => h
  invariant_subset _ := fun ⦃_⦄ h => h
  flow_subset _ _ := fun ⦃_⦄ h => h
  source_eq _ := rfl
  target_eq _ := rfl
  guard_subset _ := h
  reset_subset _ _ := fun ⦃_⦄ h => h

private theorem jumpFromZero {g : Set Point} (h : 0 ∈ g) :
    (withGuard g).Reachable (true, 0) := by
  apply ((withGuard g).reachable_iff_timedPath _).mpr
  exact ⟨(false, 0), rfl, .single ⟨.inr (), .jump (.step 0 0 h trivial trivial)⟩⟩

-- The original singleton-guard execution survives after the guard is enlarged.
example : (withGuard Set.univ).Reachable (true, 0) :=
  (relaxGuard (Set.subset_univ ({0} : Set Point))).reachable (jumpFromZero rfl)

private theorem emptyGuard_path_location {s t : Bool × Point}
    (path : Relation.ReflTransGen (fun a b => ∃ label, (withGuard ∅).Transition label a b) s t) :
    s.1 = t.1 := by
  induction path with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨_, step⟩ := hstep
    cases step with
    | time ht => exact ih.trans ht.location_eq
    | jump hj =>
      cases hj with
      | step _ _ hg _ _ => exact False.elim hg

-- With an empty guard, time steps alone cannot carry the initial location to true.
example : ¬ (withGuard ∅).Reachable (true, 0) := by
  intro h
  obtain ⟨s, hs, path⟩ := ((withGuard ∅).reachable_iff_timedPath _).mp h
  have hs' : s.1 = false := congrArg Prod.fst (Set.mem_singleton_iff.mp hs)
  exact Bool.noConfusion (hs'.symm.trans (emptyGuard_path_location path))
