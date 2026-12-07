/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.LinearDifferentialStability

/-! Regression tests for the continuous-time stability criterion, including a non-real
boundary eigenvalue and transport of the bound to an explicitly scaled norm. -/

open Filter Topology MathlibExt.Analysis.ODE.LinearDifferentialStability
open scoped Matrix Matrix.Norms.Operator

/-- The scalar generator `-1` has a uniform decay estimate in twice the maximum norm. -/
example : ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ v : Fin 1 → ℝ,
    2 * ‖NormedSpace.exp (t • ((-1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) *ᵥ v‖ ≤
      M * Real.exp (-(c * t)) * (2 * ‖v‖) := by
  exact (linear_differential_stability_criterion _ (fun v => 2 * ‖v‖)
    (a := 2) (b := 2) (by norm_num) (by norm_num) (fun _ => le_rfl) (fun _ => le_rfl)).out 1 2 |>.mp
      (Matrix.isHurwitz_smul_one (by norm_num))

/-- The real rotation generator has the non-real eigenvalue `i`, so its real solutions do
not all decay. This rules out accepting the closed left half-plane. -/
example : ¬ ∀ x : ℝ → Fin 2 → ℝ,
    (∀ t : ℝ, 0 < t → HasDerivAt x ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x t) t) →
    Tendsto x atTop (𝓝 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  have hI : Complex.I ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
    change ¬ IsUnit (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) Complex.I -
      A.map (algebraMap ℝ ℂ))
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have h : algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) Complex.I -
        A.map (algebraMap ℝ ℂ) = !![Complex.I, 1; -1, Complex.I] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.algebraMap_matrix_apply]
    rw [h, Matrix.det_fin_two_of]
    simp [Complex.I_mul_I]
  intro h
  have hA : A.IsHurwitz :=
    (linear_differential_stability_criterion A (fun v => ‖v‖) (a := 1) (b := 1) zero_lt_one
      zero_lt_one (by simp) (by simp)).out 3 1 |>.mp h
  simpa using hA Complex.I hI
