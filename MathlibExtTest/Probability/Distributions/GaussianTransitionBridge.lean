/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.GaussianTransitionBridge

open MeasureTheory ProbabilityTheory

-- Unequal variances, and a nonzero displacement.
example : ∫ z : ℝ, gaussianPDFReal z 2 5 * gaussianPDFReal 1 1 z =
    gaussianPDFReal 1 3 5 := by
  simpa using integral_gaussianPDFReal_transition (u := 1) (v := 2) (by norm_num) (by norm_num) 5 1

-- A zero-variance Lebesgue density cannot be treated like a positive-variance transition.
example : (∫ z : ℝ, gaussianPDFReal z 0 0 * gaussianPDFReal 0 1 z) < gaussianPDFReal 0 1 0 := by
  simpa using gaussianPDFReal_pos 0 1 0 one_ne_zero
