/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PositiveDiagonalCycleCriterion
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix SimpleGraph

namespace PositiveDiagonalCycleTest

private def triangle : Matrix (Fin 3) (Fin 3) ℝ := !![0, 2, 1; 1, 0, 2; 2, 1, 0]

private lemma triangle_sign (i j : Fin 3) (h : i ≠ j) :
    (triangle i j = 0 ∧ triangle j i = 0) ∨ 0 < triangle i j * triangle j i := by
  fin_cases i <;> fin_cases j <;> norm_num [triangle] at *

private lemma triangle_adj {i j : Fin 3} (h : i ≠ j) : triangle.symmetrizerSupport.Adj i j := by
  refine ⟨h, ?_, ?_⟩ <;> fin_cases i <;> fin_cases j <;> norm_num [triangle] at *

private def loop : triangle.symmetrizerSupport.Walk 0 0 :=
  .cons (triangle_adj (by decide : (0 : Fin 3) ≠ 1))
    (.cons (triangle_adj (by decide : (1 : Fin 3) ≠ 2))
      (.cons (triangle_adj (by decide : (2 : Fin 3) ≠ 0)) .nil))

private lemma loop_simple : loop.IsCycle := by
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · apply Walk.IsPath.mk'
    change ([1, 2, 0] : List (Fin 3)).Nodup
    decide
  · decide

-- All opposite entries have matching signs, but the triangle products are 8 and 1.
example : ¬ triangle.HasBalancedSimpleCycles ∧ ¬ triangle.IsPosSymmetrizable := by
  have h : ¬ triangle.HasBalancedSimpleCycles := by
    intro hb
    have he := hb 0 loop loop_simple
    simp only [Walk.darts_reverse, List.map_reverse, List.prod_reverse, List.map_map] at he
    norm_num [loop, triangle, Function.comp_def] at he
  exact ⟨h, fun hs => h ((triangle.isPosSymmetrizable_iff_sign_simpleCycles.mp hs).2)⟩

-- Negative off-diagonal entries cause no difficulty when their two signs match.
private def twoComponents : Matrix (Fin 3) (Fin 3) ℝ := !![4, -2, 0; -1, 3, 0; 0, 0, 9]
private def w : Fin 3 → ℝ := ![1, 2, 1]
private def v : Fin 3 → ℝ := ![1, 2, 3]

private lemma w_pos (i : Fin 3) : 0 < w i := by fin_cases i <;> norm_num [w]
private lemma w_balance (i j : Fin 3) : w i * twoComponents i j = w j * twoComponents j i := by
  fin_cases i <;> fin_cases j <;> norm_num [w, twoComponents]

example : ∃ d : Fin 3 → ℝ, (∀ i, 0 < d i) ∧
    (diagonal d * twoComponents * (diagonal d)⁻¹).IsSymm := by
  have hs : twoComponents.IsPosSymmetrizable := by
    apply isPosSymmetrizable_iff.mpr
    refine ⟨w, w_pos, Matrix.IsSymm.ext fun i j => ?_⟩
    simpa only [diagonal_mul] using w_balance j i
  exact twoComponents.exists_pos_diagonal_similarity_iff.mpr
    (twoComponents.isPosSymmetrizable_iff_sign_simpleCycles.mp hs)

-- Changing only the isolated vertex needs a component scale, not one global scale.
example : (∃! k : twoComponents.symmetrizerSupport.ConnectedComponent → ℝ,
    (∀ C, 0 < k C) ∧ ∀ i, v i = k (twoComponents.symmetrizerSupport.connectedComponentMk i) * w i) ∧
    ¬ ∃ t : ℝ, ∀ i, v i = t * w i := by
  constructor
  · apply (positive_balance_iff_unique_component_scale w_pos w_balance v).mp
    constructor
    · intro i; fin_cases i <;> norm_num [v]
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [v, twoComponents]
  · rintro ⟨t, ht⟩
    have h₀ := ht 0
    have h₂ := ht 2
    norm_num [v, w] at h₀ h₂
    exact (by norm_num : (1 : ℝ) ≠ 3) (h₀.trans h₂.symm)

-- A one-way nonzero entry must be rejected even when the mutual support has no edges.
example : ¬ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsPosSymmetrizable := by
  intro h
  have h' := ((isPosSymmetrizable_iff_sign_simpleCycles _).mp h).1 0 1 (by decide)
  norm_num at h'

end PositiveDiagonalCycleTest
