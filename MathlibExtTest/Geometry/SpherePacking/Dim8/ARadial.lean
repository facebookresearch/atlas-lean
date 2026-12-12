/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.a.Basic
import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.a.Schwartz
import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.a.SpecialValues

/-! Tests for the integrals defining the `+1` Fourier eigenfunction `a` in dimension 8. -/

open MathlibExt.Geometry.SpherePacking MathlibExt.Quasimodular
open Complex Real

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

-- `Φ₅' r` unfolds to `z ↦ φ₀'' (-1 / z) * z ^ 2 * exp (π i r z)`.
example (r : ℝ) (z : ℂ) :
    MagicFunction.a.ComplexIntegrands.Φ₅' r z = φ₀'' (-1 / z) * z ^ 2 * cexp (π * I * r * z) :=
  rfl

-- For `r ≥ 0` the cutoff Schwartz profile `I₁'` equals the integral `RealIntegrals.I₁'`.
example (r : ℝ) (hr : 0 ≤ r) :
    (MagicFunction.a.SchwartzIntegrals.I₁' : ℝ → ℂ) r = MagicFunction.a.RealIntegrals.I₁' r :=
  MagicFunction.a.SchwartzIntegrals.I₁'_apply_of_nonneg r hr

-- `a` is the sum of the six radial functions (no cutoff).
example : (MagicFunction.FourierEigenfunctions.a : ℝ⁸ → ℂ) =
    MagicFunction.a.RadialFunctions.I₁ + MagicFunction.a.RadialFunctions.I₂
      + MagicFunction.a.RadialFunctions.I₃ + MagicFunction.a.RadialFunctions.I₄
      + MagicFunction.a.RadialFunctions.I₅ + MagicFunction.a.RadialFunctions.I₆ :=
  MagicFunction.FourierEigenfunctions.a_eq_sum_integrals_RadialFunctions

-- `φ₀''` is `1`-periodic on the upper half-plane.
example (z : ℂ) (hz : 0 < z.im) : φ₀'' (z + 1) = φ₀'' z :=
  MagicFunction.a.SpecialValues.φ₀''_add_one z hz

-- The coefficient bound `‖π i z t‖ ≤ 2π`, applied to the constant path `z = 0`.
example (t : ℝ) :
    ‖MagicFunction.a.Schwartz.SmoothI24Common.coeff (fun _ => (0 : ℂ)) t‖ ≤ 2 * π :=
  MagicFunction.a.Schwartz.SmoothI24Common.coeff_norm_le (fun _ => by simp) t
