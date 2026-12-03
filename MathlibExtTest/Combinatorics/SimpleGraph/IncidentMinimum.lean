/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
public import MathlibExt.Combinatorics.SimpleGraph.IncidentMinimum

/-! A three-vertex weighted complete graph whose row minima are 1, 5 and 1. -/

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

-- The star centered at 0 uses edges 01 and 02, with weights 5 and 1. In this tree vertex 1
-- is a leaf outside E = {0,2}. The maximum over E still yields the exact MST weight.
private theorem star_cost : (starGraph (0 : Fin 3)).edgeWeightSum weight = 6 := by
  classical
  generalize hg : starGraph (0 : Fin 3) = G
  have hedges : G.edgeFinset = {s(0, 1), s(0, 2)} := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [mem_edgeFinset, mem_edgeSet, mem_insert, mem_singleton]
      rw [← hg]
      fin_cases x <;> fin_cases y <;> decide
  rw [edgeWeightSum, hedges, sum_pair (by decide)]
  norm_num [weight]

private theorem star_minimum : (starGraph (0 : Fin 3)).IsTree ∧
    ∀ G : SimpleGraph (Fin 3), G.IsTree →
      (starGraph 0).edgeWeightSum weight ≤ G.edgeWeightSum weight := by
  refine ⟨isTree_starGraph _, fun G hG => ?_⟩
  rw [star_cost, ← endpoints_bound]
  exact hG.sum_minIncidentWeight_sub_sup'_le weight {0, 2} (by simp)

example : (starGraph (0 : Fin 3)).degree 1 = 1 ∧ (1 : Fin 3) ∉ ({0, 2} : Finset (Fin 3)) :=
  ⟨degree_starGraph_of_ne_center (by decide), by decide⟩

-- With two vertices and constant weight three, *every* spanning tree costs three, hence is
-- minimum. The eligible-root bound is attained and the omitted root contributes exactly three.
public theorem two_vertex_tight (G : SimpleGraph (Fin 2)) (hG : G.IsTree) :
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
