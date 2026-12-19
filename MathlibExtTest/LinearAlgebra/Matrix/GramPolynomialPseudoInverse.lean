/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GramPolynomialPseudoInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace Matrix.GramPolynomialTests

open Polynomial Finset

private theorem identify {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : A ≠ 0) (p : ℝ[X]) (ht : ∀ b ∈ A.positiveGramEigenvalues,
      p.eval b = b⁻¹) (hd : p.natDegree < A.positiveGramEigenvalues.card) :
    A.gramInversePolynomial = p := by
  by_contra he
  exact hd.not_ge ((gramInversePolynomial_unique_minDegree A hA).2.2 p
    ((gramPolynomial_represents_iff A p).1.mpr ht) (Ne.symm he))

-- A nondiagonal rank-one Gram matrix has a zero eigenvalue, but imposes no condition at zero.
private noncomputable def row : Matrix (Fin 1) (Fin 2) ℝ := !![1, 2]

example : row.positiveGramEigenvalues = {5} ∧ row.gramInversePolynomial = C (1 / 5) := by
  classical
  have hg : (rowᵀ * row).charpoly = X * (X - C 5) := by
    rw [charpoly_fin_two]; simp [trace_fin_two, det_fin_two, row, Matrix.mul_apply,
      show C (2 : ℝ) = (2 : ℝ[X]) from map_ofNat C 2,
      show C (5 : ℝ) = (5 : ℝ[X]) from map_ofNat C 5]; ring
  have hs : row.positiveGramEigenvalues = {5} := by
    ext b; rw [positiveGramEigenvalues, mem_filter, Multiset.mem_toFinset, hg,
      mem_roots (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _))]
    simp [IsRoot, eval_mul, sub_eq_zero]; aesop
  refine ⟨hs, identify ?_ _ ?_ ?_⟩
  · intro h
    have := congrArg (fun M : Matrix (Fin 1) (Fin 2) ℝ => M 0 0) h; norm_num [row] at this
  · simp [hs, one_div]
  · simp [hs]

private noncomputable def rect (a b : ℝ) : Matrix (Fin 2) (Fin 3) ℝ := !![0, b, 0; a, 0, 0]

private theorem gram_rect (a b : ℝ) : (rect a b)ᵀ * rect a b = diagonal ![a ^ 2, b ^ 2, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rect, Matrix.mul_apply, Fin.sum_univ_two,
    pow_two]

private theorem nodes_rect {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (rect a b).positiveGramEigenvalues = {a ^ 2, b ^ 2} := by
  classical
  ext z; rw [positiveGramEigenvalues, mem_filter, Multiset.mem_toFinset,
    mem_roots (charpoly_monic _).ne_zero, gram_rect, charpoly_diagonal, Fin.prod_univ_three]
  simp only [IsRoot, eval_mul, eval_sub, eval_X, eval_C, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, mul_eq_zero, sub_eq_zero, mem_insert, mem_singleton]
  have ha' := sq_pos_of_ne_zero ha; have hb' := sq_pos_of_ne_zero hb; aesop

-- Two distinct squared singular values give 5/4 − X/4, even though the Gram matrix is singular.
example : (rect 1 2).gramInversePolynomial = C (5 / 4) - C (1 / 4) * X := by
  classical
  have hs : (rect 1 2).positiveGramEigenvalues = {1, 4} := by
    convert nodes_rect (a := 1) (b := 2) (by norm_num) (by norm_num) using 1; norm_num
  apply identify
  · intro h
    have := congrArg (fun M : Matrix (Fin 2) (Fin 3) ℝ => M 0 1) h; norm_num [rect] at this
  · intro z hz; rw [hs] at hz; rcases mem_insert.mp hz with rfl | h
    · norm_num
    · obtain rfl := mem_singleton.mp h; norm_num
  · have h₁ : (C (5 / 4 : ℝ)).natDegree ≤ 1 := by simp
    have h₂ : (C (1 / 4 : ℝ) * X).natDegree ≤ 1 := by
      simpa only [pow_one] using natDegree_C_mul_X_pow_le (1 / 4 : ℝ) 1
    exact (natDegree_sub_le_of_le h₁ h₂).trans_lt (by norm_num [hs])

-- Repeating the positive eigenvalue does not add a derivative condition.
example : (rect 3 3).positiveGramEigenvalues = {9} ∧
    (rect 3 3).gramInversePolynomial = C (1 / 9) := by
  classical
  have hs : (rect 3 3).positiveGramEigenvalues = {9} := by
    convert nodes_rect (a := 3) (b := 3) (by norm_num) (by norm_num) using 1; norm_num
  refine ⟨hs, identify ?_ _ ?_ ?_⟩
  · intro h
    have := congrArg (fun M : Matrix (Fin 2) (Fin 3) ℝ => M 0 1) h; norm_num [rect] at this
  · simp [hs, one_div]
  · simp [hs]

-- All additions of a multiple of the modulus still work, not only the canonical polynomial.
example (q : ℝ[X]) : let A := rect 1 2
    aeval (Aᵀ * A) (A.gramInversePolynomial + A.gramInterpolationModulus * q) * Aᵀ =
      A.moorePenrose := by
  apply (gramPolynomial_represents_iff _ _).2.mpr; simp

end Matrix.GramPolynomialTests
