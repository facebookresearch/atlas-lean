/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Matching.PerfectMatching

/-! The labelled perfect-matching polytope on two vertices with three parallel edges, and the
failure of the degree-one condition on a singleton loop. -/

open EndpointMapMultigraph

private abbrev left : Fin 3 → Fin 2 := fun _ => 0
private abbrev right : Fin 3 → Fin 2 := fun _ => 1

private theorem loopless (i : Fin 3) : left i ≠ right i :=
  show (0 : Fin 2) ≠ 1 from by decide

private theorem incident_eq_self (M : Finset (Fin 3)) (u : Fin 2) :
    incident left right u M = M := by
  have hu : u = 0 ∨ u = 1 := (by decide : ∀ u : Fin 2, u = 0 ∨ u = 1) u
  ext e
  rw [mem_incident]
  rcases hu with rfl | rfl <;> simp

/-- Selecting the single edge labelled `1` gives a point of the perfect-matching polytope. -/
example : labelledEdgeIndicator ({1} : Finset (Fin 3)) ∈
    labelledPerfectMatchingPolytope left right := by
  apply labelledEdgeIndicator_mem_labelledPerfectMatchingPolytope
  apply (isLabelledPerfectMatching_iff_card_incident (fun e _ => loopless e)).mpr
  intro u
  rw [incident_eq_self, Finset.card_singleton]

private def coordinateSum : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : Fin 3, LinearMap.proj i

/-- The zero vector is not in this polytope: every generator lies in the convex hyperplane
where the coordinate sum is one. -/
example : (0 : Fin 3 → ℝ) ∉ labelledPerfectMatchingPolytope left right := by
  rw [labelledPerfectMatchingPolytope_eq_convexHull]
  intro h
  have hc : Convex ℝ (coordinateSum ⁻¹' ({1} : Set ℝ)) :=
    (convex_singleton (1 : ℝ)).linear_preimage coordinateSum
  have hs : {x | ∃ M : Finset (Fin 3), IsLabelledPerfectMatching left right M ∧
      x = labelledEdgeIndicator M} ⊆ coordinateSum ⁻¹' ({1} : Set ℝ) := by
    rintro _ ⟨M, hM, rfl⟩
    have hcard := (isLabelledPerfectMatching_iff_card_incident
      (fun e _ => loopless e)).mp hM (0 : Fin 2)
    rw [incident_eq_self] at hcard
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    change coordinateSum (labelledEdgeIndicator {i}) = 1
    fin_cases i <;> norm_num [coordinateSum, LinearMap.sum_apply, Fin.sum_univ_succ]
  have hz : coordinateSum 0 ∈ ({1} : Set ℝ) := convexHull_min hs hc h
  simp at hz

/-- A singleton loop contributes two incidences and so is not a perfect matching. -/
example : ¬ IsLabelledPerfectMatching (id : Unit → Unit) id ({()} : Finset Unit) := by
  rw [isLabelledPerfectMatching_iff]
  intro h
  have hdeg := h ()
  rw [degreeWithin_singleton_loop id id () rfl] at hdeg
  exact (by decide : (2 : ℕ) ≠ 1) hdeg
