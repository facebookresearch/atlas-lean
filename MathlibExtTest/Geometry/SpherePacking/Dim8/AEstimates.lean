/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.a.Eigenfunction
import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.a.IntegralEstimates
import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.a.PolyFourierCoeffBound

/-! Tests for the integral estimates and the Fourier transform of the eigenfunction `a` in dimension
8. -/

open MathlibExt.Geometry.SpherePacking MathlibExt.Quasimodular
open Complex Real
open scoped RealInnerProductSpace

-- `I24Common.coeff shift` is `t ↦ -π + π i * shift t`.
example (shift : ℝ → ℂ) (t : ℝ) :
    MagicFunction.a.IntegralEstimates.I24Common.coeff shift t = (-π : ℂ) + (π * I) * shift t :=
  rfl

-- The `I₆'` integrand `I₆.g` unfolds to `i φ₀''(i t) e^{-π r t}`.
example (r t : ℝ) :
    MagicFunction.a.IntegralEstimates.I₆.g r t = I * φ₀'' (I * t) * cexp (-π * r * t) :=
  rfl

-- `permI5Phase w` is the Fourier phase `v ↦ exp(-2π i ⟪v, w⟫)`.
example (w v : EuclideanSpace ℝ (Fin 8)) :
    MagicFunction.a.Fourier.permI5Phase w v = cexp ((↑(-2 * (π * ⟪v, w⟫)) : ℂ) * I) :=
  rfl

-- `exp_neg_pi_mul_div_le_exp_pi_abs` at `s = 2`.
example (r : ℝ) : rexp (-π * r / 2) ≤ rexp (π * |r|) :=
  MagicFunction.a.Schwartz.I1Decay.exp_neg_pi_mul_div_le_exp_pi_abs r 2 (by norm_num)

-- `I₂.im_parametrisation_lower` at `t = 1/2`.
example : (1 : ℝ) / 2 < (-1 / (((1 / 2 : ℝ) : ℂ) + I)).im :=
  MagicFunction.a.IntegralEstimates.I₂.im_parametrisation_lower _ ⟨by norm_num, by norm_num⟩

-- `norm_φ₀''_le_mul_exp_neg_pi_of_one_half_lt_im` applied to the constant of `norm_φ₀_le`.
example (z : UpperHalfPlane) (hz : 1 / 2 < z.im) :
    ∃ C₀ > 0, ‖φ₀'' (z : ℂ)‖ ≤ C₀ * rexp (-π) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := MagicFunction.PolyFourierCoeffBound.norm_φ₀_le
  exact ⟨C₀, hC₀_pos,
    MagicFunction.PolyFourierCoeffBound.norm_φ₀''_le_mul_exp_neg_pi_of_one_half_lt_im
      hC₀_pos hC₀ z hz⟩
