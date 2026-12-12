/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.LeftHalfLinePrimitives
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set MeasureTheory Filter

-- A discontinuous integrand can still give a uniformly continuous primitive on the entire line.
example : UniformContinuous (fun s : ℝ ↦ ∫ x in Iio s,
    (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x) := by
  let f := (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hi : Integrable f := (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const (by simp [Real.volume_Icc]))
  exact Real.uniformContinuous_integral_Iio_of_finite_lintegral
    (measurable_const.indicator measurableSet_Icc) hi.hasFiniteIntegral.ne

-- The exponential is integrable on each left half-line but not on the whole real line.
example : ∀ᵐ x : ℝ, HasDerivAt (fun b ↦ ∫ t in Iio b, Real.exp t) (Real.exp x) x :=
  Real.ae_hasDerivAt_integral_Iio_of_left_finite Real.continuous_exp.measurable.nullMeasurable
    (fun b ↦ ((integrableOn_exp_Iic b).mono_set Iio_subset_Iic_self).hasFiniteIntegral.ne)

-- Zero left integrals give a zero integral even after restricting to the positive ray.
example (h : ℝ → ℝ) (hh : Integrable h) (hz : ∀ s : ℝ, (∫ x in Iio s, h x) = 0) :
    (∫ x in Ioi (0 : ℝ), h x) = 0 := by
  have h0 := Real.ae_eq_zero_of_integral_Iio_eq_zero hh hz
  calc
    _ = ∫ _ : ℝ in Ioi (0 : ℝ), (0 : ℝ) := integral_congr_ae (ae_restrict_of_ae h0)
    _ = _ := by simp
