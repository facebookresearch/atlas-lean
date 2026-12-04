/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.WeightedGraphGameConvex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Finset MathlibExt.GameTheory.ShapleyValue MathlibExt.GameTheory.GraphGame
open MathlibExt.GameTheory.BondarevaShapleyWanted

namespace MathlibExtTest.GameTheory.WeightedGraphGameConvex

/-- A triangle with nonnegative weights `1`, `2`, `3`, and a weight-zero absent edge would
also be allowed. -/
def triangle : WeightedGraph (Fin 3) where
  weight := ![![0, 1, 2], ![1, 0, 3], ![2, 3, 0]]
  weight_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  weight_self i := by fin_cases i <;> rfl

theorem triangle_nonneg (i j : Fin 3) : 0 ≤ triangle.weight i j := by
  fin_cases i <;> fin_cases j <;> norm_num [triangle]

-- The nonnegative triangle is convex, so every marginal vector and the Shapley value are in
-- the core.
example : triangle.toGame.IsConvex := triangle.isConvex_toGame triangle_nonneg

example (e : Fin (Fintype.card (Fin 3)) ≃ Fin 3) :
    IsCoreAllocation triangle.toGame (marginalVector triangle.toGame e) :=
  (triangle.isConvex_toGame triangle_nonneg).isCoreAllocation_marginalVector e

example : IsCoreAllocation triangle.toGame (shapleyFormula triangle.toGame) :=
  (triangle.isConvex_toGame triangle_nonneg).isCoreAllocation_shapleyFormula

-- Vertex `2` joining `{0, 1}` adds its two edges, `2 + 3 = 5`, computed from the worths.
example : triangle.toGame.charFun ↑({0, 1, 2} : Finset (Fin 3)) -
    triangle.toGame.charFun ↑({0, 1} : Finset (Fin 3)) = 5 := by
  rw [show ({0, 1, 2} : Finset (Fin 3)) = insert 2 {0, 1} by decide,
    triangle.toGame_marginal (by decide)]
  simp [triangle]
  norm_num

/-- The graph of the course exercise: weights `2`, `2` and `−1` on the edges `01`, `02`, `12`. -/
def signedTriangle : WeightedGraph (Fin 3) where
  weight := ![![0, 2, 2], ![2, 0, -1], ![2, -1, 0]]
  weight_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  weight_self i := by fin_cases i <;> rfl

-- One negative edge: vertex `1` adds `0` to `∅` but `−1` to `{2}`, so the game is not convex.
example : ¬ signedTriangle.toGame.IsConvex := by
  intro h
  have h12 := h ↑({1} : Finset (Fin 3)) ↑({2} : Finset (Fin 3))
  rw [← coe_union, ← coe_inter,
    show ({1} ∪ {2} : Finset (Fin 3)) = {1, 2} by decide,
    show ({1} ∩ {2} : Finset (Fin 3)) = ∅ by decide] at h12
  simp only [WeightedGraph.toGame_charFun_coe, WeightedGraph.coalitionWorth] at h12
  simp [signedTriangle] at h12
  norm_num at h12

-- The nonnegativity hypothesis fails for exactly that edge.
example : ¬ ∀ i j, 0 ≤ signedTriangle.weight i j := by
  intro h
  have := h 1 2
  norm_num [signedTriangle] at this

-- Its cuts are still nonnegative, so the Shapley allocation is in the core although the game
-- is not convex: convexity is sufficient, not necessary.
example : IsCoreAllocation signedTriangle.toGame (shapleyFormula signedTriangle.toGame) := by
  rw [WeightedGraph.isCoreAllocation_shapleyFormula_iff]
  intro S
  have hcut : signedTriangle.cutWeight S =
      ∑ i, ∑ j, if i ∈ S ∧ j ∉ S then signedTriangle.weight i j else 0 := by
    have outer : ∀ (T : Finset (Fin 3)) (f : Fin 3 → ℝ),
        ∑ i ∈ T, f i = ∑ i, if i ∈ T then f i else 0 := fun T f => by
      rw [sum_ite_mem, univ_inter]
    rw [WeightedGraph.cutWeight, outer S]
    refine sum_congr rfl fun i _ => ?_
    rw [outer Sᶜ]
    by_cases hi : i ∈ S <;> simp [hi]
  rw [hcut]
  simp only [Fin.sum_univ_three]
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S <;> simp [h0, h1, h2, signedTriangle]

end MathlibExtTest.GameTheory.WeightedGraphGameConvex
