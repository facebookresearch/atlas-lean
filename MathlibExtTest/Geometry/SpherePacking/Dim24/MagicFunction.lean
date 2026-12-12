/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.a.Eigenfunction
import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.a.IntegralEstimates
import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.b.Eigenfunction
import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.GaussianFourier
import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.g.FourierSign
import MathlibExt.Geometry.SpherePacking.Dim24.MainTheorem

/-! Tests for the eigenfunctions `a₂₄`, `b₂₄`, the magic function `f₂₄` and its scaling in
dimension 24. -/

open MathlibExt.Geometry.SpherePacking.Dim24
open MathlibExt.Geometry.SpherePacking.Dim24.a.SchwartzIntegrals
open Complex Real MeasureTheory
open scoped FourierTransform ModularForm MatrixGroups

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-! ### The `+1` eigenfunction `a₂₄` -/

-- The kernel `φ₂₄''` is `1`-periodic on the upper half-plane.
example (z : ℂ) (hz : 0 < z.im) : φ₂₄'' (z + 1) = φ₂₄'' z := φ₂₄''_add_one z hz

-- On `[0, ∞)` the Schwartz profile is the contour-integral profile, and `a₂₄` is radial.
example (r : ℝ) (hr : 0 ≤ r) : a₂₄Profile r = a₂₄' r := a₂₄Profile_apply_of_nonneg r hr

example (x : ℝ²⁴) : a₂₄ x = a₂₄' (‖x‖ ^ 2) := a₂₄_apply x

-- `a₂₄` is the sum of its six Schwartz pieces.
example : a₂₄ = I₁ + I₂ + I₃ + I₄ + I₅ + I₆ := a₂₄_eq_sum

-- `a₂₄` is fixed by the Fourier transform [CKMRV, Lemma 2.1], which maps `I₅` to `I₆`.
example : FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ) a₂₄ = a₂₄ := eig_a₂₄

example : FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ) I₅ = I₆ := a.Fourier.perm_I₅

-- Schwartz decay of the contour piece `I₂₄₆'` on `[0, ∞)`.
example (k n : ℕ) : ∃ C, ∀ x : ℝ, 0 ≤ x → ‖x‖ ^ k * ‖iteratedFDeriv ℝ n I₂₄₆' x‖ ≤ C :=
  a.IntegralEstimates.I₆.decay' k n

/-! ### The `-1` eigenfunction `b₂₄` -/

example (x : ℝ²⁴) :
    b₂₄ x = MathlibExt.Geometry.SpherePacking.Dim24.b.RealIntegrals.b₂₄' (‖x‖ ^ 2) :=
  b₂₄_apply x

example : b₂₄ 0 = 0 := b₂₄_zero

example : 𝓕 (b₂₄ : ℝ²⁴ → ℂ) = -(b₂₄ : ℝ²⁴ → ℂ) := fourier_b₂₄

example : 𝓕 (b₂₄ : ℝ²⁴ → ℂ) 0 = 0 := fourier_b₂₄_zero

-- `ψ_S ∣₋₁₀ (S T S) = -ψ_T`.
example : ψS₂₄ ∣[(-10 : ℤ)] (ModularGroup.S * ModularGroup.T * ModularGroup.S) = -ψT₂₄ :=
  b.ψS₂₄_slash_STS

/-! ### The Gaussian integral -/

example : (∫ x : ℝ²⁴, Real.exp (-Real.pi * (‖x‖ ^ 2) / 1)) = (1 : ℝ) ^ 12 :=
  integral_gaussian_rexp₂₄ 1 one_pos

/-! ### The magic function `f₂₄` and its scaling -/

-- The Cohn–Elkies conditions: `f₂₄(0) = 1`, `Re f₂₄ ≤ 0` for `‖x‖² ≥ 4`, `Re 𝓕 f₂₄ ≥ 0`.
example : f₂₄ 0 = 1 := f₂₄_zero

example (x : ℝ²⁴) (hx : 4 ≤ ‖x‖ ^ 2) : (f₂₄ x).re ≤ 0 := re_f₂₄_nonpos hx

example (x : ℝ²⁴) : 0 ≤ (𝓕 f₂₄ x).re := re_fourier_f₂₄_nonneg x

-- `e^{iπu} + e^{-iπu} - 2 = -4 sin²(πu/2)`.
example (u : ℝ) :
    cexp (((π * u : ℝ) : ℂ) * I) + cexp (-(((π * u : ℝ) : ℂ) * I)) - 2 =
      -((4 * (Real.sin (π * u / 2)) ^ 2 : ℝ) : ℂ) :=
  exp_add_exp_sub_two_eq_neg_four_sin_sq₂₄ u

example (x : ℝ²⁴) : scaledMagic₂₄ x = f₂₄ ((2 : ℝ) • x) := scaledMagic₂₄_apply x

example (x : ℝ²⁴) :
    𝓕 scaledMagic₂₄ x = ((2 : ℝ) ^ 24)⁻¹ • 𝓕 f₂₄ ((2⁻¹ : ℝ) • x) :=
  fourier_scaledMagic₂₄_apply x
