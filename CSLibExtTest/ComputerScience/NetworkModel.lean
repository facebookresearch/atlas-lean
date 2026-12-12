/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.NetworkModel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the geometry of feasible rate allocations

A shared link with fractional and duplicated routing tests convex combinations, separating
halfspaces, bounded finite hulls, and positive feasible rates. A network with a used and an
unused source tests rate updates and link-load invariance, including failure at a negative rate.
Empty source and link index sets are tested separately.
-/

namespace CSLibExtTest.ComputerScience.NetworkModel

open Cslib.Algorithms.Networking
open scoped Matrix

private noncomputable def weighted : RateNetwork 1 2 where
  capacity := fun _ => 3
  routing := fun _ => ![1 / 2, 2]
  capacity_pos := fun _ => by norm_num
  routing_nonneg := by
    intro _ s
    fin_cases s <;> norm_num

example : (1 / 3 : ℝ) • (![2, 1 / 2] : Fin 2 → ℝ) +
    (2 / 3 : ℝ) • ![4, 1 / 4] ∈ weighted.feasible := by
  apply (NetworkModel.feasible_geometry weighted).1
  · norm_num [RateNetwork.mem_feasible_iff, weighted, Fin.forall_fin_two, Fin.sum_univ_two]
  · norm_num [RateNetwork.mem_feasible_iff, weighted, Fin.forall_fin_two, Fin.sum_univ_two]
  · norm_num
  · norm_num
  · norm_num

example : ∃ (m : ℕ) (f : Fin m → (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (b : Fin m → ℝ),
    (∀ i, f i ![2, 1 / 2] ≤ b i) ∧ ∃ i, b i < f i ![4, 1] := by
  obtain ⟨m, f, b, h⟩ := (NetworkModel.feasible_geometry weighted).2.1
  have hx : ![2, 1 / 2] ∈ weighted.feasible := by
    norm_num [RateNetwork.mem_feasible_iff, weighted, Fin.forall_fin_two, Fin.sum_univ_two]
  have hy : ![4, 1] ∉ weighted.feasible := by
    norm_num [RateNetwork.mem_feasible_iff, weighted, Fin.forall_fin_two, Fin.sum_univ_two]
  rw [h] at hx hy
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hx hy
  obtain ⟨i, hi⟩ := not_forall.mp hy
  exact ⟨m, f, b, hx, i, lt_of_not_ge hi⟩

example : Bornology.IsBounded weighted.feasible ∧
    ∃ V : Finset (Fin 2 → ℝ), weighted.feasible = convexHull ℝ (V : Set (Fin 2 → ℝ)) ∧
      ![4, 1] ∉ convexHull ℝ (V : Set (Fin 2 → ℝ)) := by
  have hroutes : ∀ s, (weighted.route s).Nonempty := by
    intro s
    refine ⟨0, ?_⟩
    fin_cases s <;> norm_num [RateNetwork.mem_route_iff, weighted]
  obtain ⟨hb, V, hV⟩ := (NetworkModel.feasible_geometry weighted).2.2.1 hroutes
  refine ⟨hb, V, hV, ?_⟩
  rw [← hV]
  norm_num [RateNetwork.mem_feasible_iff, weighted, Fin.forall_fin_two, Fin.sum_univ_two]

example : ∃ x ∈ weighted.feasible, 0 < x 0 ∧ 0 < x 1 ∧ x 0 / 2 + 2 * x 1 ≤ 3 := by
  obtain ⟨x, hx, hpos⟩ := (NetworkModel.feasible_geometry weighted).2.2.2.1
  refine ⟨x, hx, hpos 0, hpos 1, ?_⟩
  have hload := (weighted.mem_feasible_iff.1 hx).2 0
  simpa [weighted, Fin.sum_univ_two, div_eq_mul_inv, mul_comm] using hload

private def unused : RateNetwork 1 2 where
  capacity := fun _ => 3
  routing := fun _ => ![2, 0]
  capacity_pos := fun _ => by norm_num
  routing_nonneg := by
    intro _ s
    fin_cases s <;> norm_num

example : ![1, 7] ∈ unused.feasible ∧
    unused.routing *ᵥ ![1, 7] = unused.routing *ᵥ ![1, 1] := by
  have hs : unused.route 1 = ∅ := by
    ext l
    simp [RateNetwork.mem_route_iff, unused]
  have hx : ![1, 1] ∈ unused.feasible := by
    norm_num [RateNetwork.mem_feasible_iff, unused, Fin.forall_fin_two, Fin.sum_univ_two]
  have hupdate : Function.update (![1, 1] : Fin 2 → ℝ) 1 7 = ![1, 7] := by
    ext s
    fin_cases s <;> simp
  simpa only [hupdate] using
    (NetworkModel.feasible_geometry unused).2.2.2.2 1 hs ![1, 1] hx 7 (by norm_num)

example : Function.update (![1, 1] : Fin 2 → ℝ) 1 (-1) ∉ unused.feasible := by
  norm_num [RateNetwork.mem_feasible_iff, unused, Fin.forall_fin_two, Fin.sum_univ_two]

private def noLinks : RateNetwork 0 1 where
  capacity := fun l => l.elim0
  routing := fun l => l.elim0
  capacity_pos := fun l => l.elim0
  routing_nonneg := fun l => l.elim0

example : Function.update (fun _ : Fin 1 => (2 : ℝ)) 0 5 ∈ noLinks.feasible := by
  apply ((NetworkModel.feasible_geometry noLinks).2.2.2.2 0 (by
    ext l
    exact l.elim0) (fun _ => 2) (by
    simp [RateNetwork.mem_feasible_iff]) 5 (by norm_num)).1

private def noSources : RateNetwork 1 0 where
  capacity := fun _ => 3
  routing := fun _ s => s.elim0
  capacity_pos := fun _ => by norm_num
  routing_nonneg := fun _ s => s.elim0

example : ∃ V : Finset (Fin 0 → ℝ),
    noSources.feasible = convexHull ℝ (V : Set (Fin 0 → ℝ)) :=
  ((NetworkModel.feasible_geometry noSources).2.2.1 fun s => s.elim0).2

end CSLibExtTest.ComputerScience.NetworkModel
