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

-- A window of positive length gives an infinite lower integral when the base is Lebesgue measure.
example : (∫⁻ x : ℝ, volume (Ioc x (x + 1))) = ∞ := by
  rw [lintegral_sliding_window_mass]
  simp

-- Negative window width, in contrast, gives zero even though the base measure is infinite.
example : (∫⁻ x : ℝ, volume (Ioc x (x + (-1)))) = 0 := by
  rw [lintegral_sliding_window_mass]
  norm_num

-- The signed increment for a point mass has a negative integral when shifted left.
example (t : ℝ) :
    Integrable (fun x : ℝ ↦ (dirac t).real (Iic (x + (-2))) - (dirac t).real (Iic x)) ∧
    (∫ x : ℝ, (dirac t).real (Iic (x + (-2))) - (dirac t).real (Iic x)) = -2 := by
  simpa using integral_cumulative_increment (dirac t) (-2)

-- For a probability measure the absolute integral for its standard CDF is just the shift length.
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    (∫ x : ℝ, |cdf μ (x + c) - cdf μ x|) = |c| := by
  simp_rw [cdf_eq_real]
  simpa using integral_abs_cumulative_increment μ c
