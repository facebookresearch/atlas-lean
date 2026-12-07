/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Log.GaudronRemondFactorialLogBound

open Real
open scoped Nat

-- Item 1 at `g = 1`, where the maximum is `1`, and at `g = 4`.
example : ((1 : ℕ) : ℝ) ≤ 2 * max 1 (log ((1 : ℕ)! : ℝ)) :=
  GaudronRemond.le_two_mul_max_log_factorial_and_log_pi_mul_exp_le.1 1 le_rfl

example : (4 : ℝ) ≤ 2 * max 1 (log 24) := by
  have := GaudronRemond.le_two_mul_max_log_factorial_and_log_pi_mul_exp_le.1 4 (by norm_num)
  norm_num [Nat.factorial] at this
  exact this

-- Item 2, in the form `log(π e) ≤ 50 / 23`.
example : log (π * exp 1) ≤ 50 / 23 := by
  have := GaudronRemond.le_two_mul_max_log_factorial_and_log_pi_mul_exp_le.2
  linarith
