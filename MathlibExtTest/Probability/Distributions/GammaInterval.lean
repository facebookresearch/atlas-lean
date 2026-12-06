/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.GammaInterval

/-! # Tests for the gamma probability of an interval

* A one-point interval has probability `0`, and so has the interval integral.
* Negative witness: reversing the bounds negates the interval integral, while the reversed
  interval is empty, so the hypothesis `u ≤ v` cannot be dropped.
-/

open MeasureTheory ProbabilityTheory Set

example : (gammaMeasure 2 1).real (Icc (3 : ℝ) 3) = 0 := by
  rw [gammaMeasure_real_Icc two_pos one_pos le_rfl, intervalIntegral.integral_same]

-- Negative witness: `[1, 0]` is empty, but the integral from `1` to `0` is minus the probability
-- of `[0, 1]`.
example : (gammaMeasure 2 1).real (Icc (1 : ℝ) 0) = 0 ∧
    ∫ x in (1 : ℝ)..0, gammaPDFReal 2 1 x = -(gammaMeasure 2 1).real (Icc 0 1) := by
  refine ⟨by simp, ?_⟩
  rw [intervalIntegral.integral_symm, gammaMeasure_real_Icc two_pos one_pos zero_le_one]
