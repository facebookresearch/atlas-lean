/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogFactorialAsymptotics
import Mathlib.Tactic

/-!
# Tests for the first-order asymptotics of `log n!`

The two limits give the exponential growth rate of the central binomial coefficients:
`log C(2n, n) / n → 2 log 2`.
-/

@[expose] public section

open Filter Topology Nat
open MathlibExt.Analysis.SpecialFunctions.LogFactorialAsymptotics

namespace MathlibExtTest.Analysis.SpecialFunctions.LogFactorialAsymptotics

/-- `log C(2n, n) / n → 2 log 2`: the central binomial coefficients grow like `4 ^ n` to first
order in the exponent. -/
theorem tendsto_log_centralBinom_div :
    Tendsto (fun n : ℕ => Real.log ((2 * n).choose n : ℝ) / n) atTop (𝓝 (2 * Real.log 2)) := by
  have h := tendsto_log_factorial_two_mul_sub_div_sub_log.sub tendsto_log_factorial_div_sub_log
  rw [show 2 * Real.log 2 - 1 - -1 = 2 * Real.log 2 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hfac : ((2 * n).choose n : ℝ) * (n ! : ℝ) * (n ! : ℝ) = ((2 * n) ! : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
    rw [show 2 * n - n = n by omega] at this
    exact_mod_cast this
  have hpos1 : (0 : ℝ) < (2 * n).choose n := by exact_mod_cast Nat.choose_pos (by omega)
  have hpos2 : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have hlog : Real.log ((2 * n) ! : ℝ) =
      Real.log ((2 * n).choose n : ℝ) + Real.log (n ! : ℝ) + Real.log (n ! : ℝ) := by
    rw [← hfac, Real.log_mul (by positivity) hpos2.ne', Real.log_mul hpos1.ne' hpos2.ne']
  rw [hlog]
  ring

end MathlibExtTest.Analysis.SpecialFunctions.LogFactorialAsymptotics
