/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.BilinearForm.ReciprocalIsometryKernels
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace LinearMap.BilinForm.ReciprocalKernelTests

open Matrix Polynomial

private abbrev V := Fin 2 → ℚ
private abbrev M : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, 0]
private noncomputable abbrev B : LinearMap.BilinForm ℚ V := Matrix.toBilin' 1

private theorem nd : B.Nondegenerate := Matrix.Nondegenerate.toBilin'
  (Matrix.nondegenerate_of_det_ne_zero (by simp))

private noncomputable def quarterTurn : B.IsometryEquiv B := by
  have hu : IsUnit M.det := by norm_num [M, det_fin_two]
  let e := M.toLinearEquiv' (M.invertibleOfIsUnitDet hu)
  have eq : M.transpose * (1 : Matrix (Fin 2) (Fin 2) ℚ) * M = 1 := by
    rw [Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, Matrix.mul_apply, Fin.sum_univ_two]
  have hb : B.comp M.toLin' M.toLin' = B := (Matrix.toBilin'_comp 1 M M).trans
    (congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ => Matrix.toBilin' A) eq)
  exact { e with map_app' := fun x y => LinearMap.congr_fun (LinearMap.congr_fun hb x) y }

-- The rational quarter-turn has nonsplit characteristic polynomial X²+1. Apply the kernel
-- identity to that very polynomial, not to a product of linear factors over a larger field.
example : let a := quarterTurn.toLinearEquiv.toLinearMap
    ¬ a.charpoly.Splits ∧ LinearMap.ker (aeval a a.charpoly) = B.orthogonal
      (LinearMap.range (aeval a (C (a.charpoly.coeff 0)⁻¹ * a.charpoly.reverse))) := by
  let a := quarterTurn.toLinearEquiv.toLinearMap
  have hc : a.charpoly = X ^ 2 + C 1 := by
    change M.toLin'.charpoly = _
    rw [Matrix.charpoly_toLin', Matrix.charpoly_fin_two]
    norm_num [M, Matrix.trace, Fin.sum_univ_two, det_fin_two]
  constructor
  · change ¬ a.charpoly.Splits; rw [hc]; intro hs
    obtain ⟨t, ht⟩ := hs.exists_eval_eq_zero (by rw [degree_X_pow_add_C (by decide)]; decide)
    simp only [eval_add, eval_pow, eval_X, eval_C] at ht
    nlinarith [sq_nonneg t]
  · exact B.ker_aeval_eq_orthogonal_range_reciprocal nd quarterTurn a.charpoly (by simp [hc])

-- Coprimality with X−1 also gives orthogonality for the quarter-turn's quadratic factor.
example : let a := quarterTurn.toLinearEquiv.toLinearMap
    LinearMap.ker (aeval a (X ^ 2 + C (1 : ℚ))) ≤
      B.orthogonal (LinearMap.ker (aeval a ((X : ℚ[X]) - 1))) := by
  apply B.ker_aeval_le_orthogonal_ker_of_coprime_reciprocal nd quarterTurn
    (X ^ 2 + C 1) (X - 1) (by simp)
  have he : (X ^ 2 + C (1 : ℚ)).reverse = X ^ 2 + 1 := by
    rw [reverse_add_C]; simp [reverse, add_comm]
  have h0 : ((X : ℚ[X]) ^ 2 + C 1).coeff 0 = 1 := by simp
  rw [he, h0, inv_one, map_one, one_mul]
  refine ⟨C (1/2 : ℚ), -C (1/2 : ℚ) * (X + 1), ?_⟩
  have half : C (1/2 : ℚ) + C (1/2 : ℚ) = 1 := by rw [← map_add]; norm_num
  linear_combination half

-- No positive-degree assumption is needed. A nonzero constant has monic reciprocal one.
example (c : ℚ) (h : c ≠ 0) :
    LinearMap.ker (aeval quarterTurn.toLinearEquiv.toLinearMap (C c)) =
      B.orthogonal (LinearMap.range (1 : Module.End ℚ V)) := by
  have k : C ((C c : ℚ[X]).coeff 0)⁻¹ * (C c).reverse = 1 := by
    simp only [coeff_C_zero, reverse_C, ← map_mul, inv_mul_cancel₀ h, map_one]
  simpa only [k, map_one] using
    B.ker_aeval_eq_orthogonal_range_reciprocal nd quarterTurn (C c) (by simpa using h)

end LinearMap.BilinForm.ReciprocalKernelTests
