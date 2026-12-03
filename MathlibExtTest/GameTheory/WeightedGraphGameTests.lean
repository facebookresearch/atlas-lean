/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.WeightedGraphGame
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.GraphGame
open MathlibExt.GameTheory.BondarevaShapleyWanted
open MathlibExt.GameTheory.ShapleyValue

private def twoVertices (w : ℝ) : WeightedGraph (Fin 2) where
  weight i j := if i = j then 0 else w
  weight_symm i j := by
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  weight_self _ := by simp

-- An edge is internal to the grand coalition, but not to either singleton.
example : (twoVertices (-2)).coalitionWorth (Finset.univ : Finset (Fin 2)) = -2 := by
  norm_num [WeightedGraph.coalitionWorth, twoVertices, Fin.sum_univ_succ]

example : (twoVertices (-2)).coalitionWorth {0} = 0 := by
  simp [WeightedGraph.coalitionWorth, twoVertices]

-- A negative cut makes the core empty; a positive edge admits the equal split.
example : ¬ ∃ x, IsCoreAllocation (twoVertices (-2)).toGame x := by
  rw [WeightedGraph.exists_isCoreAllocation_iff]
  intro h
  have hneg := h ({0} : Finset (Fin 2))
  have hcompl : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  norm_num [WeightedGraph.cutWeight, hcompl, twoVertices] at hneg

example : IsCoreAllocation (twoVertices 6).toGame (twoVertices 6).halfDegree := by
  rw [WeightedGraph.isCoreAllocation_halfDegree_iff]
  intro S
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  by_cases h : i = j <;> norm_num [twoVertices, h]

example : (twoVertices 6).halfDegree 0 = 3 := by
  norm_num [WeightedGraph.halfDegree, twoVertices, Fin.sum_univ_succ]

-- Even a negative edge is split between its endpoints in the Shapley formula.
example : shapleyFormula (twoVertices (-2)).toGame 0 = -1 := by
  rw [WeightedGraph.shapleyFormula_toGame]
  norm_num [WeightedGraph.halfDegree, twoVertices, Fin.sum_univ_succ]

example : shapleyFormula (twoVertices (-2)).toGame 1 = -1 := by
  rw [WeightedGraph.shapleyFormula_toGame]
  norm_num [WeightedGraph.halfDegree, twoVertices, Fin.sum_univ_succ]
