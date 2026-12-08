/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.CovarianceShift
import Mathlib.Tactic.NormNum

/-! # Tests for covariance shift (C-SHIFT) normalization -/

namespace Domains.Biology.Omics.CovarianceShift.Tests

open Matrix MathlibExt.Probability.FiniteProbability

/-- Non-vacuity of the full-rank clause, with one gene, two samples, expressions `1` and `e` and
biases `1`: the observed log expressions are `0` and `1`, whose empirical variance is `1 / 4`, so
`C̃ = (1 / 4)` has full rank and the fifth item of `cshift_spec` applies; its first part says that
`A_0 = C̃` is positive definite. -/
example : (shiftMatrix (covMatrix (fun _ : Fin 2 => ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹)
    (fun i (_ : Fin 1) => Real.log (1 * ![1, Real.exp 1] i))) 0).PosDef := by
  have h := cshift_spec (κ := Fin 1) (ι := Fin 2) (fun i _ => ![1, Real.exp 1] i) (fun _ => 1)
    (fun i _ => by fin_cases i <;> simp [Real.exp_pos]) (fun _ => one_pos)
  refine (h.2.2.2.2 ?_).1
  rw [det_unique]
  simp [covMatrix_apply, covariance, expectation, Fin.sum_univ_two]
  norm_num

/-- The shifted covariance of the identity matrix of size `2` at `α = 0`: `1ᵀ I⁻¹ 1 = 2`, so
`v(0) = 1 / 2` and `C_0 = I - (1 / 2) 1 1ᵀ`, whose determinant is `0` and whose squared Frobenius
norm is `1`. -/
example : maxShift (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 = 1 / 2 ∧
    (shiftedCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 0).det = 0 ∧
    ∑ n, ∑ m, shiftedCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 n m ^ 2 = 1 := by
  have hv : maxShift (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 = 1 / 2 := by
    simp [maxShift, shiftMatrix, dotProduct]
  refine ⟨hv, ?_, ?_⟩
  · simp [shiftedCov, shiftMatrix, hv, det_fin_two]
    norm_num
  · simp [shiftedCov, shiftMatrix, hv, Fin.sum_univ_two]
    norm_num

/-- `IsNormalization` for one gene: for `C̃ = (1)`, the zero matrix is a C-SHIFT normalization,
attained at `α = 0`, where `A_0 = (1)` is positive definite, `v(0) = 1` and `C_0 = 0`, whose
squared Frobenius norm `0` is at most that of any `C_α`. -/
example : IsNormalization (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 := by
  have h0 : shiftedCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [shiftedCov, shiftMatrix, maxShift]
  refine ⟨0, by simpa [shiftMatrix] using PosDef.one, isMinOn_iff.mpr fun β _ => ?_, h0.symm⟩
  simp only [h0, Matrix.zero_apply]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
  positivity

/-- Without full rank the domain can be empty: for `C̃ = 0` of size `2`, as when the observed log
expressions of two genes are constant, no `α` makes `A_α = α 1ᵀ + 1 αᵀ` positive definite, since
the vector `(1, -1)` gives `(1, -1) A_α (1, -1)ᵀ = 0`. -/
example (α : Fin 2 → ℝ) : ¬ (shiftMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) α).PosDef := by
  intro h
  have := (posDef_iff_dotProduct_mulVec.mp h).2 (x := ![1, -1]) (by simp [funext_iff])
  simp [shiftMatrix, dotProduct, mulVec, Fin.sum_univ_two] at this
  linarith

end Domains.Biology.Omics.CovarianceShift.Tests
