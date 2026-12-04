/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Hurwitz `3 × 3` matrices with a decoupled last coordinate

A real `3 × 3` matrix `J` whose last column is `(0, 0, J 2 2)` has the characteristic polynomial
`(z - J 2 2) (z² - τ z + Δ)`, where `τ` and `Δ` are the trace and the determinant of its upper left
`2 × 2` block. So `J` is Hurwitz (`Matrix.IsHurwitz`) when `J 2 2 < 0`, `τ < 0` and `Δ > 0`, by the
Routh–Hurwitz criterion for a monic quadratic (`Polynomial.isHurwitz_monicQuadratic_iff`). Such
matrices are the Jacobians of planar systems coupled to a relaxing third variable.

## Main results

* `Matrix.isHurwitz_of_col_two_eq_zero`: the criterion above.
-/

@[expose] public section

namespace Matrix

/-- **Hurwitz criterion for a `3 × 3` matrix with a decoupled last coordinate.** A real `3 × 3`
matrix `J` with `J 0 2 = J 1 2 = 0` is Hurwitz (`Matrix.IsHurwitz`) when `J 2 2 < 0` and its upper
left `2 × 2` block has negative trace, `J 0 0 + J 1 1 < 0`, and positive determinant,
`J 0 0 * J 1 1 - J 0 1 * J 1 0 > 0`.

Source: standard; not stated in the cited source. The proof expands `det (z - J)` along its last
column and applies the Routh–Hurwitz criterion for a monic quadratic. -/
theorem isHurwitz_of_col_two_eq_zero (J : Matrix (Fin 3) (Fin 3) ℝ) (h02 : J 0 2 = 0)
    (h12 : J 1 2 = 0) (h22 : J 2 2 < 0) (hτ : J 0 0 + J 1 1 < 0)
    (hΔ : 0 < J 0 0 * J 1 1 - J 0 1 * J 1 0) : J.IsHurwitz := by
  intro z hz
  have hdet : (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) z - J.map (algebraMap ℝ ℂ)).det =
      (z - (J 2 2 : ℂ)) * (z ^ 2 + ((-(J 0 0 + J 1 1) : ℝ) : ℂ) * z +
        ((J 0 0 * J 1 1 - J 0 1 * J 1 0 : ℝ) : ℂ)) := by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.det_fin_three, h02, h12]
    ring
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, hdet] at hz
  rcases mul_eq_zero.1 hz with h | h
  · rw [sub_eq_zero.1 h]
    simpa using h22
  · refine ((Polynomial.isHurwitz_monicQuadratic_iff (-(J 0 0 + J 1 1))
      (J 0 0 * J 1 1 - J 0 1 * J 1 0)).2 ⟨by linarith, hΔ⟩) z ?_
    simpa using h

end Matrix
