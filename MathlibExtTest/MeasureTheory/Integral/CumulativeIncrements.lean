/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.CumulativeIncrements
import Mathlib.Probability.CDF

open MeasureTheory Measure Set ProbabilityTheory
open scoped ENNReal

-- For Lebesgue measure, the width-one window has lower integral equal to infinity.
example : (∫⁻ x : ℝ, volume (Ioc x (x + 1))) = ∞ := by
  rw [lintegral_sliding_window_mass]
  simp

-- At width −1 the lower integral is zero despite infinite Lebesgue mass (`Real.volume_univ`).
example : (∫⁻ x : ℝ, volume (Ioc x (x + (-1)))) = 0 := by
  rw [lintegral_sliding_window_mass]
  norm_num

-- At shift −2 the signed cumulative increment of a point mass is integrable with integral −2.
example (t : ℝ) :
    Integrable (fun x : ℝ ↦ (dirac t).real (Iic (x + (-2))) - (dirac t).real (Iic x)) ∧
    (∫ x : ℝ, (dirac t).real (Iic (x + (-2))) - (dirac t).real (Iic x)) = -2 := by
  simpa using integral_cumulative_increment (dirac t) (-2)

-- For a probability measure the absolute integral for its standard CDF is just the shift length.
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    (∫ x : ℝ, |cdf μ (x + c) - cdf μ x|) = |c| := by
  simp_rw [cdf_eq_real]
  simpa using integral_abs_cumulative_increment μ c
