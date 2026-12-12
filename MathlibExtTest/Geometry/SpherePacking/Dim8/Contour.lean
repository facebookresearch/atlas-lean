/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePacking.MagicFunction.IntegralParametrisations
import MathlibExt.Geometry.SpherePacking.MagicFunction.Measure
import MathlibExt.Geometry.SpherePacking.MagicFunction.WedgeSetContour

/-! Tests for the contour parametrisations, measures and the Möbius inversion of the magic-function
integrals. -/

open MathlibExt.Geometry.SpherePacking MathlibExt.Geometry.SpherePacking.MagicFunction

-- `z₁` is the segment `t ↦ -1 + i t` on `[0, 1]`.
example (t : Set.Icc (0 : ℝ) 1) : Parametrisations.z₁ t = -1 + Complex.I * ((t : ℝ) : ℂ) :=
  rfl

-- The extended ray `z₆'` takes the value `2 i` at `t = 2`.
example : Parametrisations.z₆' 2 = Complex.I * ((2 : ℝ) : ℂ) :=
  Parametrisations.z₆'_eq_of_mem (by norm_num [Set.mem_Ici])

-- The extended horizontal segment `z₂'` has imaginary part `1` everywhere, also off `[0, 1]`.
example : (Parametrisations.z₂' 5).im = 1 :=
  Parametrisations.im_z₂'_eq_one 5

-- `μIoc01` is Lebesgue measure restricted to `(0, 1]`.
example : Integration.μIoc01 =
    (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1) :=
  rfl

-- The coefficient `c(t) = -π t` has norm `π t` at `t = 2`.
example : ‖Integration.SmoothIntegralIciOne.coeff 2‖ = Real.pi * 2 :=
  Integration.SmoothIntegralIciOne.coeff_norm 2 (by norm_num [Set.mem_Ici])

-- The derivative of `mobiusInv` at `i` is `1 / i ^ 2`.
example : deriv mobiusInv Complex.I = (1 : ℂ) / Complex.I ^ (2 : ℕ) :=
  deriv_mobiusInv Complex.I
