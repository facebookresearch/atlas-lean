/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GammaConvolution
import Mathlib.Tactic.NormNum

/-!
# Tests for the convolution of gamma laws of natural shape

The shape-2 density at a point, the shape-2 law as the convolution of two exponential laws, and the
shape-3 law as a threefold convolution.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathlibExtTest.Probability.Distributions.GammaConvolution

/-- The shape-2 gamma density of rate `1` at `1` is `exp (-1)`. -/
example : gammaPDF 2 1 1 = ENNReal.ofReal (Real.exp (-1)) := by
  have h := gammaPDF_natCast_add_one_of_nonneg 1 1 zero_le_one
  norm_num at h
  exact h

/-- The shape-2 density convolution at `n = 0`: the exponential densities of rate `2` convolve to
the shape-2 density at `x = 1`. -/
example : ∫⁻ y, gammaPDF 1 2 y * gammaPDF 1 2 (-y + 1) = gammaPDF 2 2 1 := by
  have h := lintegral_gammaPDF_natCast_add_one_mul_gammaPDF_one 0 (show (0 : ℝ) < 2 by norm_num) 1
  norm_num at h
  exact h

/-- Two exponential laws of rate `r > 0` convolve to the gamma law of shape `2`. -/
example {r : ℝ} (hr : 0 < r) : expMeasure r ∗ expMeasure r = gammaMeasure 2 r := by
  have h := gammaMeasure_natCast_add_one_conv_expMeasure 0 hr
  norm_num at h
  exact h

/-- Three exponential laws of rate `r > 0` convolve to the gamma law of shape `3`. -/
example {r : ℝ} (hr : 0 < r) :
    (expMeasure r ∗ expMeasure r) ∗ expMeasure r = gammaMeasure 3 r := by
  have h2 : expMeasure r ∗ expMeasure r = gammaMeasure 2 r := by
    have h := gammaMeasure_natCast_add_one_conv_expMeasure 0 hr
    norm_num at h
    exact h
  have h3 := gammaMeasure_natCast_add_one_conv_expMeasure 1 hr
  norm_num at h3
  rw [h2, h3]

end MathlibExtTest.Probability.Distributions.GammaConvolution
