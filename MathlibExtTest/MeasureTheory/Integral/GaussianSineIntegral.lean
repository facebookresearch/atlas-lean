/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.GaussianSineIntegral

open MeasureTheory Real

-- A negative weight at an atom reverses the slope; positivity of the weight is not required.
example : HasDerivAt (fun z : ℝ ↦ -exp (sin z)) (-1) 0 := by
  have h := (hasDerivAt_weighted_exp_sin (μ := Measure.dirac (0 : ℝ))
    (integrable_const (-1 : ℝ)) 0).2
  simpa using h

-- With unit weight at the origin the integrated second derivative at π/2 is −e.
example : HasDerivAt (deriv (fun z : ℝ ↦ exp (sin z))) (-exp 1) (π / 2) := by
  have h := (hasDerivAt_deriv_weighted_exp_sin (μ := Measure.dirac (0 : ℝ))
    (integrable_const (1 : ℝ)) (π / 2)).2
  simpa using h

-- The derivative formula determines the ordinary derivative at zero, without a totalized integral
-- of a nonintegrable expression.
example : deriv (fun z : ℝ ↦ ∫ y : ℝ, exp (-(y ^ 2) + sin (z + y))) 0 =
    ∫ y : ℝ, exp (-(y ^ 2) + sin y) * cos y := by
  simpa using (hasDerivAt_gaussian_exp_sin 0).deriv

-- The source function is differentiable on the entire line, not only at the evaluation point.
example : Differentiable ℝ (fun z : ℝ ↦ ∫ y : ℝ, exp (-(y ^ 2) + sin (z + y))) :=
  fun x ↦ (hasDerivAt_gaussian_exp_sin x).differentiableAt
