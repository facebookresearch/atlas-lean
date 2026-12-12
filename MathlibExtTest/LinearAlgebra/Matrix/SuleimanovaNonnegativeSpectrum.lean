/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SuleimanovaNonnegativeSpectrum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Examples of Suleimanova spectra

Two entrywise nonnegative real matrices realize spectra with one positive eigenvalue
and strictly negative remaining eigenvalues. Their traces distinguish equality from strict
inequality in the spectral sum condition. The list `1, -2` violates that condition.
-/

open Polynomial

namespace Suleimanova

/- The adjacency matrix of the triangle, with a zero on every diagonal entry. -/
private def zeroTraceMatrix : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; 1, 0, 1; 1, 1, 0]

private theorem zeroTraceMatrix_nonneg (i j : Fin 3) : 0 ≤ zeroTraceMatrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num [zeroTraceMatrix]

private theorem zeroTraceMatrix_trace : zeroTraceMatrix.trace = 0 := by
  norm_num [zeroTraceMatrix, Matrix.trace_fin_three_of]

private theorem zeroTraceMatrix_charpoly : zeroTraceMatrix.charpoly = (X - C 2) * (X + 1) ^ 2 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  norm_num [Matrix.charmatrix_apply, Matrix.diagonal_apply, zeroTraceMatrix, C_ofNat]
  ring

private theorem zeroTraceMatrix_roots : zeroTraceMatrix.charpoly.roots = {2, -1, -1} := by
  refine Eq.trans ?_ (roots_multiset_prod_X_sub_C ({2, -1, -1} : Multiset ℝ))
  apply congrArg Polynomial.roots
  rw [zeroTraceMatrix_charpoly, pow_two]
  simp [C_ofNat]

private theorem zeroTraceMatrix_rootMultiplicity_neg_one :
    rootMultiplicity (-1) zeroTraceMatrix.charpoly = 2 := by
  classical
  rw [← count_roots, zeroTraceMatrix_roots]
  norm_num

/- A nonsymmetric nonnegative matrix with strictly positive spectral sum. -/
private def positiveTraceMatrix : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 2; 2, 0, 2; 3, 1, 0]

private theorem positiveTraceMatrix_nonneg (i j : Fin 3) : 0 ≤ positiveTraceMatrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num [positiveTraceMatrix]

private theorem positiveTraceMatrix_trace : positiveTraceMatrix.trace = 1 := by
  norm_num [positiveTraceMatrix, Matrix.trace_fin_three_of]

private theorem positiveTraceMatrix_charpoly :
    positiveTraceMatrix.charpoly = (X - 4) * (X + 1) * (X + 2) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  norm_num [Matrix.charmatrix_apply, Matrix.diagonal_apply, positiveTraceMatrix, C_ofNat]
  ring

private theorem positiveTraceMatrix_roots : positiveTraceMatrix.charpoly.roots = {4, -1, -2} := by
  refine Eq.trans ?_ (roots_multiset_prod_X_sub_C ({4, -1, -2} : Multiset ℝ))
  apply congrArg Polynomial.roots
  rw [positiveTraceMatrix_charpoly]
  norm_num [C_ofNat]
  ring

/- The linear coefficient would force the trace to be `-1`, despite a nonnegative diagonal. -/
private theorem charpoly_ne_of_negative_sum (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : ∀ i j, 0 ≤ M i j) : M.charpoly ≠ (X - 1) * (X + 2) := by
  intro h
  have ht := M.trace_eq_neg_charpoly_coeff
  rw [h] at ht
  norm_num [mul_coeff_one, coeff_add, coeff_sub, coeff_one] at ht
  have hn : 0 ≤ M.trace := Finset.sum_nonneg fun i _ => hM i i
  rw [ht] at hn
  norm_num at hn

-- Both independently evaluated matrices are instances of the public construction.
example : Matrix.suleimanovaMatrix (![2, -1, -1] : Fin 3 → ℝ) = zeroTraceMatrix := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp only [Matrix.suleimanovaMatrix, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
  · norm_num [Fin.sum_univ_two, zeroTraceMatrix]
  · rename_i j; fin_cases j <;> norm_num [zeroTraceMatrix]
  · rename_i i; fin_cases i <;> norm_num [Fin.sum_univ_two, zeroTraceMatrix]
  · rename_i i j; fin_cases i <;> fin_cases j <;> norm_num [zeroTraceMatrix]

example : Matrix.suleimanovaMatrix (![4, -1, -2] : Fin 3 → ℝ) = positiveTraceMatrix := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp only [Matrix.suleimanovaMatrix, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
  · norm_num [Fin.sum_univ_two, positiveTraceMatrix]
  · rename_i j; fin_cases j <;> norm_num [positiveTraceMatrix]
  · rename_i i; fin_cases i <;> norm_num [Fin.sum_univ_two, positiveTraceMatrix]
  · rename_i i j; fin_cases i <;> fin_cases j <;> norm_num [positiveTraceMatrix]

-- The singleton list (0) satisfies the theorem: the tail is empty and the trace bound is tight.
example : ∃ A : Matrix (Fin 1) (Fin 1) ℝ, (∀ i j, 0 ≤ A i j) ∧ A.charpoly = X := by
  let l : Fin 1 → ℝ := fun _ ↦ 0
  have h := Matrix.suleimanova_nonnegative_spectrum (n := 0) l (fun i ↦ i.elim0)
    (by simp [l])
  exact ⟨_, h.1, by simpa [l] using h.2⟩

end Suleimanova
