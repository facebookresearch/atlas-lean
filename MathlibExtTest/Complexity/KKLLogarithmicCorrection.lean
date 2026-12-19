/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.KKLLogarithmicCorrection
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.ExponentialBounds

open MathlibExt.Complexity Finset Real Set
open scoped BigOperators

-- The bound with coefficient `C = 1` on `0 < x ≤ 1/2`, since `8 (log 3 - 1) < 1`.
example : ∀ x ∈ Ioc (0 : ℝ) (1 / 2), exp (-2 - 1 * x ^ 2) ≤ ((1 - x) / (1 + x)) ^ (1 / x) :=
  (kkl_logarithmic_correction.2.2 1).mpr (by linarith [Real.log_three_lt_d9])

-- At `x = 1/2` the sharp coefficient gives equality: both sides equal `1/9`.
example : exp (-2 - 8 * (log 3 - 1) * (1 / 2 : ℝ) ^ 2) = 1 / 9 := by
  rw [show -2 - 8 * (log 3 - 1) * (1 / 2 : ℝ) ^ 2 = -(2 * log 3) by ring, exp_neg,
    ← log_rpow (by norm_num : (0 : ℝ) < 3), exp_log (by positivity)]
  norm_num

example : ((1 - 1 / 2) / (1 + 1 / 2) : ℝ) ^ (1 / (1 / 2 : ℝ)) = 1 / 9 := by
  rw [show (1 / (1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  norm_num

-- Any smaller coefficient fails, already at `x = 1/2`.
example (C : ℝ) (hC : C < 8 * (log 3 - 1)) :
    ¬ exp (-2 - C * (1 / 2 : ℝ) ^ 2) ≤ ((1 - 1 / 2) / (1 + 1 / 2) : ℝ) ^ (1 / (1 / 2 : ℝ)) := by
  rw [show (1 / (1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, not_le]
  have h : exp (-(2 * log 3)) = 1 / 9 := by
    rw [exp_neg, ← log_rpow (by norm_num : (0 : ℝ) < 3), exp_log (by positivity)]
    norm_num
  have := exp_lt_exp.mpr (show -(2 * log 3) < -2 - C * (1 / 2 : ℝ) ^ 2 by nlinarith)
  rw [h] at this
  norm_num at this ⊢
  linarith

example (C : ℝ) (hC : C < 8 * (log 3 - 1)) :
    ¬ ∀ x ∈ Ioc (0 : ℝ) (1 / 2), exp (-2 - C * x ^ 2) ≤ ((1 - x) / (1 + x)) ^ (1 / x) :=
  fun h => absurd ((kkl_logarithmic_correction.2.2 C).mp h) (not_le.mpr hC)
