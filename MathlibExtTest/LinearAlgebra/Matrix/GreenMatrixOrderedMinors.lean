/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GreenMatrixOrderedMinors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Nonprincipal minors with zero generators and crossing index intervals

The separated three-by-three minor is negative even though one of its selected generators
vanishes. In contrast, applying the unguarded product to a strictly overlapping two-by-two
minor would give a nonzero value for a singular matrix.
-/

open Matrix
namespace Matrix.GreenMatrix.Examples

private def p : Fin 6 → ℝ := ![2, -1, 3, 4, -2, 1]
private def q : Fin 6 → ℝ := ![0, 5, 0, -3, 2, 7]
private def A : Matrix (Fin 6) (Fin 6) ℝ := fun i j ↦ p (min i j) * q (max i j)
private def rows₃ : Fin 3 ↪o Fin 6 := OrderEmbedding.ofStrictMono ![0, 3, 4] (by decide)
private def cols₃ : Fin 3 ↪o Fin 6 := OrderEmbedding.ofStrictMono ![1, 2, 5] (by decide)
private def rows₂ : Fin 2 ↪o Fin 6 := OrderEmbedding.ofStrictMono ![0, 1] (by decide)
private def cols₂ : Fin 2 ↪o Fin 6 := OrderEmbedding.ofStrictMono ![3, 4] (by decide)
private def touch : Fin 2 ↪o Fin 6 := OrderEmbedding.ofStrictMono ![1, 4] (by decide)

-- Verify the Green entries independently of the factorization.
example : A.submatrix rows₃ cols₃ = !![10, 0, 14; 3, -9, 28; -2, 6, -14] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, p, q, rows₃, cols₃, min_def, max_def]

private lemma separated_det : (A.submatrix rows₃ cols₃).det = -420 := by
  have he := ordered_minor_det p q rows₃ cols₃
  have hs : ∀ s : Fin 2, max (rows₃ s.castSucc) (cols₃ s.castSucc) <
      min (rows₃ s.succ) (cols₃ s.succ) := by decide
  rw [show (A.submatrix rows₃ cols₃).det = _ from he, ite_eq_left hs, Fin.prod_univ_two]
  norm_num [p, q, rows₃, cols₃, min_def, max_def]

private lemma crossed_det : (A.submatrix rows₂ cols₂).det = 0 := by
  have he := ordered_minor_det p q rows₂ cols₂
  have hn : ¬∀ s : Fin 1, max (rows₂ s.castSucc) (cols₂ s.castSucc) <
      min (rows₂ s.succ) (cols₂ s.succ) := by decide
  exact he.trans (ite_eq_right hn)

-- The endpoint product would be −68 if one omitted the separation condition.
example : p 0 * q 4 * (p 1 * q 3 - p 3 * q 1) = -68 := by norm_num [p, q]

example : max (rows₂ 0) (touch 0) = min (rows₂ 1) (touch 1) ∧
    (A.submatrix rows₂ touch).det = 0 := by
  refine ⟨by decide, ?_⟩
  apply (ordered_minor_det p q rows₂ touch).trans
  exact ite_eq_right (by decide)

example : q 2 = 0 ∧ (A.submatrix rows₃ cols₃).det ≠ 0 := by
  rw [separated_det]; norm_num [q]

end Matrix.GreenMatrix.Examples
