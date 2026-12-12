/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RealDiagonalization
import Mathlib.Tactic.NormNum

/-! # Tests for descent of diagonalization -/

open Matrix

-- An arbitrary complex change of basis is enough if its diagonal is real.
example {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (d : n → ℝ)
    (U : (Matrix n n ℂ)ˣ)
    (h : A.map Complex.ofReal = U * diagonal (Complex.ofReal ∘ d) * U⁻¹) :
    ∃ (P : Matrix n n ℝ) (w : n → ℝ), IsUnit P ∧ A = P * diagonal w * P⁻¹ := by
  apply (A.real_diagonalization_iff_complex).mpr
  refine ⟨⟨U, _, U.isUnit, by simpa only [Matrix.coe_units_inv] using h⟩, ?_⟩
  rw [h, spectrum.units_conjugate, spectrum_diagonal]
  rintro _ ⟨i, rfl⟩
  rfl

-- A planar quarter-turn cannot have a real diagonalizing basis: i is in its complex spectrum.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    ¬ ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ), IsUnit P ∧ A = P * diagonal d * P⁻¹ := by
  intro A h
  have hi : Complex.I ∈ spectrum ℂ (A.map Complex.ofReal) := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    norm_num [A, Matrix.det_fin_two, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
  have := ((A.real_diagonalization_iff_complex).mp h).2 Complex.I hi
  norm_num at this
