/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WalkLengthGeneratingFunctions
import Mathlib.Tactic.FinCases

/-!
# Tests for `MathlibExt.Combinatorics.WalkLengthGeneratingFunctions`

1. Positive nonzero test (`test_walkGenMatrix_transferMatrix_fibonacci`):
   applies `walkGenMatrix_transferMatrix` to the $2 \times 2$ Fibonacci transfer matrix
   $G = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ over $\mathbb{Z}$, verifying all six
   transfer-matrix identities, the nonzero walk count $[z^4] F_{00} = 5$, and the nonzero
   characteristic determinant coefficient $[z^2] \det(I - z G) = -1$.
2. Genuine negative boundary test (`test_boundary_plus_sign_denominator_not_inverse`):
   replaces the transfer denominator $I - z G$ with the wrong-sign matrix $I + z G$ on the same
   Fibonacci matrix $G$ and shows $(I + z G) \cdot \mathrm{walkGenMatrix}(G) \ne I$.
-/

namespace MathlibExtTest.Combinatorics.WalkLengthGeneratingFunctions

open MetaMathlibExt

/-- The $2 \times 2$ Fibonacci weighted adjacency matrix
$\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$. -/
private def fibG : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]

/-- Positive nonzero test: `walkGenMatrix_transferMatrix` on the $2 \times 2$ Fibonacci matrix
$G = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ over $\mathbb{Z}$, checking all six clauses,
$[z^4] F_{00} = 5 \ne 0$, and $[z^2] \det(I - z G) = -1 \ne 0$. -/
theorem test_walkGenMatrix_transferMatrix_fibonacci :
    PowerSeries.coeff 4 (walkGenMatrix fibG 0 0) = 5 ∧
    Matrix.map (walkGenMatrix fibG) PowerSeries.constantCoeff = 1 ∧
    walkGenDenominator fibG * walkGenMatrix fibG = 1 ∧
    walkGenMatrix fibG * walkGenDenominator fibG = 1 ∧
    Matrix.det (walkGenDenominator fibG) • walkGenMatrix fibG =
      Matrix.adjugate (walkGenDenominator fibG) ∧
    PowerSeries.constantCoeff (Matrix.det (walkGenDenominator fibG)) = 1 ∧
    PowerSeries.coeff 2 (Matrix.det (walkGenDenominator fibG)) = -1 := by
  obtain ⟨hcoeff, hconst, hleft, hright, hadj, hdet0⟩ := walkGenMatrix_transferMatrix fibG
  have h4 : PowerSeries.coeff 4 (walkGenMatrix fibG 0 0) = 5 := by
    rw [hcoeff 4 0 0]
    decide
  have hdet2 : PowerSeries.coeff 2 (Matrix.det (walkGenDenominator fibG)) = -1 := by
    rw [Matrix.det_fin_two]
    simp [walkGenDenominator, fibG, PowerSeries.coeff_X, PowerSeries.coeff_mul]
    decide
  exact ⟨h4, hconst, hleft, hright, hadj, hdet0, hdet2⟩

/-- Negative boundary test: using the wrong sign $I + z G$ instead of $I - z G$ on the Fibonacci
matrix breaks the transfer-matrix inverse identity (at $[z^1](0, 0)$ the product has coefficient
$2 \ne 0$). -/
theorem test_boundary_plus_sign_denominator_not_inverse :
    (1 + (PowerSeries.X : PowerSeries ℤ) • fibG.map PowerSeries.C) * walkGenMatrix fibG ≠ 1 := by
  intro h
  have h00 := congrArg (fun M => PowerSeries.coeff 1 (M 0 0)) h
  have hcoeff := (walkGenMatrix_transferMatrix fibG).1
  rw [add_mul, one_mul, Matrix.smul_mul] at h00
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply,
    smul_eq_mul, map_add, PowerSeries.coeff_succ_X_mul, Fin.sum_univ_two,
    PowerSeries.coeff_C_mul, hcoeff 1 0 0, hcoeff 0 0 0, hcoeff 0 1 0, pow_one, pow_zero] at h00
  have hlhs : fibG 0 0 + (fibG 0 0 * (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
      fibG 0 1 * (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0) = 2 := by decide
  have hrhs : PowerSeries.coeff 1 ((1 : Matrix (Fin 2) (Fin 2) (PowerSeries ℤ)) 0 0) = 0 := by
    simp
  rw [hlhs, hrhs] at h00
  omega

end MathlibExtTest.Combinatorics.WalkLengthGeneratingFunctions
