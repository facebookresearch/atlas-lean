/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.SineSeriesODE

open Real

-- Coefficients `1 / n ^ 2` (with `C = 1`, `α = 2`): the sine series is continuous.
example : Continuous fun x ↦ ∑' n : ℕ, (1 / (n : ℝ) ^ (2 : ℝ)) * sin (n * x) :=
  FourierSineODE.continuous_sine_series (C := 1) (α := 2) (by norm_num) fun n _ ↦ by
    rw [abs_of_nonneg (by positivity), one_div]

-- The same coefficients: the divided series solves `y'' + 2 y = g` at `x = 1`.
example : deriv (deriv fun x ↦ ∑' n : ℕ,
      (1 / (n : ℝ) ^ (2 : ℝ)) / (2 - (n : ℝ) ^ 2) * sin (n * x)) 1 +
    2 * ∑' n : ℕ, (1 / (n : ℝ) ^ (2 : ℝ)) / (2 - (n : ℝ) ^ 2) * sin (n * 1) =
      ∑' n : ℕ, (1 / (n : ℝ) ^ (2 : ℝ)) * sin (n * 1) :=
  (FourierSineODE.contDiff_and_solves_sine_series (C := 1) (α := 2) (by norm_num) fun n _ ↦ by
    rw [abs_of_nonneg (by positivity), one_div]).2 1

-- A single mode `a₁ = 1`: the solution `sin x` (coefficient `1 / (2 - 1)`) is `C²`.
example : ContDiff ℝ 2 fun x ↦ ∑' n : ℕ,
    (if n = 1 then (1 : ℝ) else 0) / (2 - (n : ℝ) ^ 2) * sin (n * x) :=
  (FourierSineODE.contDiff_and_solves_sine_series (C := 1) (α := 2) (by norm_num)
    fun n hn ↦ by
      split_ifs with h
      · subst h; norm_num
      · simp only [abs_zero]; positivity).1
