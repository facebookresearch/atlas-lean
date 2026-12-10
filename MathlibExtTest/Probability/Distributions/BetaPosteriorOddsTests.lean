/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.BetaPosteriorOdds

open MeasureTheory ProbabilityTheory Set

-- With no data or with two failures the threshold has strictly positive posterior mass.
example {y : unitInterval} (hy : 0 < (y : ℝ)) (hy' : (y : ℝ) < 1) :
    0 < betaPosteriorExceedance 0 0 y ∧ 0 < betaPosteriorExceedance 2 0 y :=
  ⟨betaPosteriorExceedance_pos (by decide) hy hy', betaPosteriorExceedance_pos (by decide) hy hy'⟩

-- After no observations the posterior is uniform: the upper tail at y equals 1-y.
example (y : unitInterval) : betaPosteriorExceedance 0 0 y = 1 - (y : ℝ) := by
  rw [betaPosteriorExceedance_eq_binomial_Iic le_rfl,
    show Iic (0 : ℕ) = {0} by ext; simp, binomial_real_singleton]
  norm_num
