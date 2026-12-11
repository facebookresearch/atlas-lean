/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.CoefficientDecay
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Complex MeasureTheory Set

-- `sin` is the periodic primitive of `cos`, so its coefficients decay like `1 / |n|`.
example : ∃ C > 0, ∀ n : ℤ, n ≠ 0 →
    ‖(1 / (2 * Real.pi) : ℂ) * ∫ x in -Real.pi..Real.pi,
        (Real.sin x : ℂ) * exp (-(n * x) * I)‖ ≤ C / |(n : ℝ)| := by
  refine FourierCoefficientDecay.exists_norm_fourierCoeff_le (g := fun x ↦ (Real.cos x : ℂ))
    (fun x ↦ by simp [Real.sin_add_two_pi]) (fun a b ↦ by
      exact (Complex.continuous_ofReal.comp Real.continuous_cos).intervalIntegrable a b)
    (fun a b ↦ ⟨1, fun x _ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one x⟩) fun x ↦ ?_
  rw [intervalIntegral.integral_ofReal, integral_cos]
  simp

-- A constant function, the primitive of `0`, also satisfies the bound.
example (z : ℂ) : ∃ C > 0, ∀ n : ℤ, n ≠ 0 →
    ‖(1 / (2 * Real.pi) : ℂ) * ∫ x in -Real.pi..Real.pi, z * exp (-(n * x) * I)‖ ≤
      C / |(n : ℝ)| :=
  FourierCoefficientDecay.exists_norm_fourierCoeff_le (f := fun _ ↦ z) (g := fun _ ↦ 0)
    (fun _ ↦ rfl) (fun _ _ ↦ intervalIntegrable_const) (fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩)
    fun _ ↦ by simp
