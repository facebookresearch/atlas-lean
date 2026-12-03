/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.SimpleGraph.IncidentMinimum

/-! The path on three vertices has two eligible leaves and one ineligible internal vertex. -/

namespace SimpleGraph.IncidentMinimumTest

open Finset

-- Complete-graph costs: both path edges cost five, the edge between its leaves costs one.
-- The diagonal costs zero and must never enter a row minimum.
private def weight : Sym2 (Fin 3) → ℝ := Sym2.lift
  ⟨fun i j => if i = j then 0 else if i = 1 ∨ j = 1 then 5 else 1,
    fun i j => by by_cases h : i = j <;> simp [h, Ne.symm, or_comm]⟩

private theorem row {v : Fin 3} (u : Fin 3) (h : u ≠ v) (k : ℝ)
    (hu : weight s(v, u) = k) (hl : ∀ x ≠ v, k ≤ weight s(v, x)) :
    minIncidentWeight weight v = k :=
  le_antisymm ((minIncidentWeight_le weight h).trans_eq hu) (le_minIncidentWeight weight v hl)

private theorem row_zero : minIncidentWeight weight 0 = 1 := by
  apply row 2 (by decide) _ (by norm_num [weight])
  intro x hx
  fin_cases x <;> norm_num [weight] at *

private theorem row_one : minIncidentWeight weight 1 = 5 := by
  apply row 0 (by decide) _ (by norm_num [weight])
  intro x hx
  fin_cases x <;> norm_num [weight] at *

private theorem row_two : minIncidentWeight weight 2 = 1 := by
  apply row 0 (by decide) _ (by norm_num [weight])
  intro x hx
  fin_cases x <;> norm_num [weight] at *

private theorem endpoints_bound :
    (∑ v, minIncidentWeight weight v) -
      ({0, 2} : Finset (Fin 3)).sup' (by simp) (minIncidentWeight weight) = 6 := by
  simp [Fin.sum_univ_succ, sup'_insert, sup'_singleton, row_zero, row_one, row_two]
  norm_num

private theorem path_cost : (pathGraph 3).edgeWeightSum weight = 10 := by
  apply Eq.trans ((isTree_pathGraph_add_one 2).edgeWeightSum_of_eq_const weight 5 ?_)
  · norm_num
  · intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have h := pathGraph_adj.mp (he : (pathGraph 3).Adj x y)
      fin_cases x <;> fin_cases y <;> norm_num [weight] at *

-- The theorem with the two leaves as eligible roots really gives 6 ≤ 10. The internal
-- vertex has row minimum 5; using all vertices instead would only give 7 - 5 = 2.
private theorem path_endpoint_lower_bound : (6 : ℝ) ≤ (pathGraph 3).edgeWeightSum weight := by
  rw [← endpoints_bound]
  apply (isTree_pathGraph_add_one 2).eligibleRoot_lowerBound
  intro v hv
  fin_cases v
  · decide
  · obtain ⟨u, _, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
    have h0 : (0 : Fin 3) = u := hu 0 (by decide)
    have h2 : (2 : Fin 3) = u := hu 2 (by decide)
    exact (by decide : (0 : Fin 3) ≠ 2) (h0.trans h2.symm) |>.elim
  · decide

-- With two vertices and constant weight three, *every* spanning tree costs three, hence is
-- minimum. The eligible-root bound is attained and the omitted root contributes exactly three.
private theorem two_vertex_tight (G : SimpleGraph (Fin 2)) (hG : G.IsTree) :
    (∑ v : Fin 2, minIncidentWeight (fun _ => 3) v) -
        (univ : Finset (Fin 2)).sup' univ_nonempty (minIncidentWeight (fun _ => 3)) =
      G.edgeWeightSum (fun _ => 3) := by
  have hr (v : Fin 2) : minIncidentWeight (fun _ => 3) v = 3 := by
    obtain ⟨u, hu⟩ := exists_ne v
    exact le_antisymm (minIncidentWeight_le _ hu) (le_minIncidentWeight _ v fun _ _ => le_rfl)
  have hmax : (univ : Finset (Fin 2)).sup' univ_nonempty
      (minIncidentWeight (fun _ => 3)) = 3 := by
    apply le_antisymm (sup'_le _ _ (fun v _ => (hr v).le))
    exact (hr 0).symm.le.trans (le_sup' _ (mem_univ 0))
  rw [hmax, hG.edgeWeightSum_of_eq_const _ 3 (fun _ _ => rfl)]
  norm_num [hr]

end SimpleGraph.IncidentMinimumTest
