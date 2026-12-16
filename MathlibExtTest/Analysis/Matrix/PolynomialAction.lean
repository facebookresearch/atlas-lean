/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.PolynomialAction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for Euclidean polynomial action bounds -/

open Matrix Polynomial WithLp

private abbrev entries : Fin 3 → ℝ := ![-3, 0, 2]
private noncomputable abbrev poly : ℝ[X] := X ^ 2 - C 2

-- A singular indefinite matrix and a polynomial with p(0) = -2. The spectral maximum is 7.
example (v : EuclideanSpace ℝ (Fin 3)) :
    ‖toLp 2 (aeval (diagonal entries) poly *ᵥ v)‖ ≤ 7 * ‖v‖ := by
  have hA := isHermitian_diagonal entries
  refine (hA.norm_aeval_mulVec_le poly v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  apply Finset.sup'_le
  intro i _
  have hi : hA.eigenvalues i ∈ spectrum ℝ (diagonal entries) :=
    hA.spectrum_real_eq_range_eigenvalues ▸ ⟨i, rfl⟩
  rw [spectrum_diagonal] at hi
  obtain ⟨j, hj⟩ := hi
  rw [← hj]
  fin_cases j <;> norm_num [entries, poly]

-- A constant polynomial on any nonempty real symmetric matrix needs no degree restriction.
example {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) (v : EuclideanSpace ℝ n) :
    ‖toLp 2 (aeval A (C (-2 : ℝ)) *ᵥ v)‖ ≤ 2 * ‖v‖ := by
  simpa using (isHermitian_iff_isSymm.mpr hA).norm_aeval_mulVec_le (C (-2 : ℝ)) v
