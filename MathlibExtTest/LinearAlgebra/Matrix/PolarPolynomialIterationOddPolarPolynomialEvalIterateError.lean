/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIterationOddPolarPolynomialEvalIterateError
import Mathlib.Tactic.NormNum

/-!
# Tests for the spectral error of odd polar iterations

One Newton–Schulz step on a 2-by-2 diagonal compact SVD with distinct singular values: the
spectral error is the larger of the two scalar errors.
-/

namespace MathlibExtTest.LinearAlgebra.Matrix.PolarPolynomialIterationOddPolarPolynomialEvalIterateError

open _root_.Matrix Function Polynomial

open scoped Matrix.Norms.L2Operator in
example : ‖(1 * diagonal (![2, 1/2] : Fin 2 → ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).polarFactor
      - (oddPolarPolynomialEval (C (3/2 : ℝ) + monomial 1 (-1/2 : ℝ)))^[1]
        (1 * diagonal (![2, 1/2] : Fin 2 → ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)‖
    = 2 := by
  have hU : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = 1 := by simp
  have hs : ∀ i : Fin 2, 0 < (![2, 1/2] : Fin 2 → ℝ) i :=
    Fin.forall_fin_two.mpr
      ⟨by simp only [Matrix.cons_val_zero]; norm_num,
        by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num⟩
  have hmain := oddPolarPolynomialEval_iterate_error (C (3/2 : ℝ) + monomial 1 (-1/2 : ℝ)) 1
    (1 * diagonal (![2, 1/2] : Fin 2 → ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)
    1 1 (![2, 1/2] : Fin 2 → ℝ) hU hU rfl hs (by norm_num)
  have hmem := hmain.1
  have hub := hmain.2
  have hv0 : |1 - (oddPolarScalarEval (C (3/2 : ℝ) + monomial 1 (-1/2 : ℝ)))^[1]
      ((![2, 1/2] : Fin 2 → ℝ) 0)| = 2 := by
    simp only [Function.iterate_one, oddPolarScalarEval, Matrix.cons_val_zero,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_monomial, pow_one]
    norm_num
  have hv1 : |1 - (oddPolarScalarEval (C (3/2 : ℝ) + monomial 1 (-1/2 : ℝ)))^[1]
      ((![2, 1/2] : Fin 2 → ℝ) 1)| = 5 / 16 := by
    simp only [Function.iterate_one, oddPolarScalarEval, Matrix.cons_val_one,
      Matrix.cons_val_zero, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_monomial,
      pow_one]
    norm_num
  have hle : ∀ j : Fin 2, |1 - (oddPolarScalarEval (C (3/2 : ℝ) + monomial 1 (-1/2 : ℝ)))^[1]
      ((![2, 1/2] : Fin 2 → ℝ) j)| ≤ 2 :=
    Fin.forall_fin_two.mpr ⟨by simp only [hv0, le_refl], by rw [hv1]; norm_num⟩
  have h2le : (2 : ℝ) ≤ ‖(1 * diagonal (![2, 1/2] : Fin 2 → ℝ)
      * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).polarFactor
      - (oddPolarPolynomialEval (C (3/2 : ℝ) + monomial 1 (-1/2 : ℝ)))^[1]
        (1 * diagonal (![2, 1/2] : Fin 2 → ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)‖ :=
    hub ⟨0, hv0⟩
  obtain ⟨j, hj⟩ := hmem
  have hnorm_le : ‖(1 * diagonal (![2, 1/2] : Fin 2 → ℝ)
      * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).polarFactor
      - (oddPolarPolynomialEval (C (3/2 : ℝ) + monomial 1 (-1/2 : ℝ)))^[1]
        (1 * diagonal (![2, 1/2] : Fin 2 → ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)‖ ≤ 2 := by
    rw [← hj]
    exact hle j
  exact le_antisymm hnorm_le h2le

end MathlibExtTest.LinearAlgebra.Matrix.PolarPolynomialIterationOddPolarPolynomialEvalIterateError
