/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.BigBang.BrownianEstimator
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Regression checks for Brownian weighting and the threshold convention -/

open Matrix Domains.Biology.Phylogenetics.BigBang

private noncomputable def twoTips : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 3]

private theorem twoTips_inv : twoTips⁻¹ = diagonal ![1 / 2, 1 / 3] := by
  apply Matrix.inv_eq_right_inv
  rw [twoTips, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> norm_num

-- Unequal root-to-tip lengths require unequal inverse-covariance weights.
example : information twoTips = 5 / 6 := by
  simp only [information, twoTips_inv, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  norm_num

example : rootEstimate twoTips ![5, 0] = 3 := by
  simp only [rootEstimate, information, twoTips_inv, dotProduct, Matrix.mulVec_diagonal,
    Fin.sum_univ_two]
  norm_num

-- The two observation categories are split at zero, with zero in the positive category.
example : Tree.thresholdState (-1) = false ∧ Tree.thresholdState 0 = true := by
  norm_num [Tree.thresholdState]

private def starGraph : Digraph (Fin 3) := ⟨fun i j => i = 0 ∧ j ≠ 0⟩

private def starTree : Domains.Biology.Phylogenetics.BigBang.Tree (Fin 3) where
  graph := starGraph
  root := 0
  length := fun _ j => if j = 1 then 2 else 3
  isRootedTree := Digraph.isRootedTree_iff.mpr ⟨
    fun _ h => h.2 rfl,
    fun j hj => ⟨0, ⟨rfl, hj⟩, fun _ h => h.1⟩,
    fun j => by
      by_cases h : j = 0
      · subst j
        exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨rfl, h⟩⟩
  length_pos := by intro i j h; split_ifs <;> norm_num

private theorem star_adj (a b : Fin 3) : starTree.graph.Adj a b ↔ a = 0 ∧ b ≠ 0 := Iff.rfl

private theorem star_length (a b : Fin 3) : starTree.length a b = if b = 1 then 2 else 3 := rfl

private theorem star_ancestor (a b : Fin 3) :
    Relation.ReflTransGen starTree.graph.Adj a b ↔ a = b ∨ (a = 0 ∧ b ≠ 0) := by
  constructor
  · intro h
    rcases h.cases_head with rfl | ⟨c, hc, hr⟩
    · exact Or.inl rfl
    · rcases hr.cases_head with rfl | ⟨d, hd, _⟩
      · exact Or.inr hc
      · exact (hc.2 hd.1).elim
  · rintro (rfl | h)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h

private theorem starLeaves : starTree.leaves = {1, 2} := by
  classical
  have hleaf (i : Fin 3) : i ∈ starTree.leaves ↔ i ≠ 0 := by
    rw [Tree.leaves, Digraph.mem_leaves]
    change (∀ w : Fin 3, ¬(i = 0 ∧ w ≠ 0)) ↔ i ≠ 0
    exact ⟨fun h hi => h 1 ⟨hi, by decide⟩, fun h _ h' => h h'.1⟩
  ext i
  rw [hleaf]
  fin_cases i <;> decide

private theorem starDepth : starTree.depth 0 = 0 ∧ starTree.depth 1 = 2 ∧ starTree.depth 2 = 3 := by
  norm_num [Tree.depth, Tree.sharedDepth, star_adj, star_length, star_ancestor,
    Fintype.sum_prod_type, Fin.sum_univ_three]

-- The tips have unequal variances and no shared edge after splitting at the root.
example : starTree.sharedDepth 1 2 = 0 := by
  norm_num [Tree.sharedDepth, star_adj, star_length, star_ancestor, Fintype.sum_prod_type,
    Fin.sum_univ_three]

-- At depth 2, tip 1 is counted exactly once, by the crossing arc; tip 2 is still truncated.
example : starTree.truncatedLeafCount 2 = 2 := by
  classical
  have hArcs : (Finset.univ.filter (fun e : Fin 3 × Fin 3 => starTree.graph.Adj e.1 e.2 ∧
      starTree.depth e.1 < 2 ∧ 2 ≤ starTree.depth e.2)) = {(0, 1), (0, 2)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, star_adj]
    fin_cases i <;> fin_cases j <;> norm_num [starDepth.1, starDepth.2.1, starDepth.2.2]
  have hLeaves : starTree.leaves.filter (fun v => starTree.depth v < 2) = ∅ := by
    rw [starLeaves]
    norm_num [starDepth.2.1, starDepth.2.2]
  rw [Tree.truncatedLeafCount, hLeaves, hArcs]
  decide
