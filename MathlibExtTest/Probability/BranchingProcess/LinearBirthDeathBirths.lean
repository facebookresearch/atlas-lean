/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LinearBirthDeathBirths
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Tests for the expected number of births of the linear birth–death process: no births by time
`0`; at `b = 2`, `d = 1`, `T = ln 2` (`e^{(b-d)T} = 2`), the integral form, three founders give
`B = 2 · 3 · (2 - 1) / 1 = 6`, and the large-time form `2 · 3 · 2 / 1 = 12` is twice `B`, since
`1 - e^{-(b-d)T} = 1/2`; with balanced rates `b = d = 1`, two founders give `B(3) = 6`; and the
ratio of `B(T)` to its large-time form tends to `1`. -/

public section

open Real Filter Topology MathlibExt.Probability.LinearBirthDeath

namespace MathlibExtTest.Probability.BranchingProcess.LinearBirthDeathBirths

-- No births by time `0`, for any rates and founders.
example (b d : ℝ) (x : ℕ) : expectedBirths b d 0 x = 0 := by
  simp [expectedBirths]

theorem growth_exp : exp ((2 - 1) * log 2) = 2 := by
  rw [show ((2 : ℝ) - 1) * log 2 = log 2 by ring, exp_log (by norm_num)]

-- The integral form: `B(ln 2) = ∫₀^{ln 2} 2 · 3 · e^t dt` for `b = 2`, `d = 1` and three founders.
example : expectedBirths 2 1 (log 2) 3 = ∫ t in (0 : ℝ)..log 2, 2 * (3 * exp ((2 - 1) * t)) := by
  rw [expectedBirths_eq_integral (by norm_num) (by norm_num) (log_nonneg (by norm_num))]
  norm_num

-- Three founders, `b = 2`, `d = 1`, `T = ln 2`: `B = 2 · 3 · (2 - 1) / (2 - 1) = 6`.
theorem three_founders : expectedBirths 2 1 (log 2) 3 = 6 := by
  rw [expectedBirths_eq_of_ne (by norm_num) (by norm_num) (log_nonneg (by norm_num))
    (by norm_num), growth_exp]
  norm_num

-- The large-time form `2 · 3 · 2 / (2 - 1) = 12` times `1 - e^{-(b-d)T} = 1/2` gives `B = 6`.
example : 2 * (3 : ℕ) * exp ((2 - 1) * log 2) / (2 - 1) * (1 - exp (-((2 - 1) * log 2))) = 6 ∧
    expectedBirths 2 1 (log 2) 3 =
      2 * (3 : ℕ) * exp ((2 - 1) * log 2) / (2 - 1) * (1 - exp (-((2 - 1) * log 2))) := by
  refine ⟨?_, expectedBirths_eq_mul_one_sub (by norm_num) (by norm_num)
    (log_nonneg (by norm_num)) (by norm_num) 3⟩
  rw [exp_neg, growth_exp]
  norm_num

-- Balanced rates `b = d = 1`, two founders: `B(3) = 1 · 2 · 3 = 6`.
example : expectedBirths 1 1 3 2 = 6 := by
  rw [expectedBirths_self (by norm_num) (by norm_num)]
  norm_num

-- With `b = 2`, `d = 1` and one founder, `B(T) / (2 e^T)` tends to `1`.
example : Tendsto (fun T ↦ expectedBirths 2 1 T 1 / (2 * (1 : ℕ) * exp ((2 - 1) * T) / (2 - 1)))
    atTop (𝓝 1) :=
  tendsto_expectedBirths_div (by norm_num) (by norm_num) one_ne_zero

end MathlibExtTest.Probability.BranchingProcess.LinearBirthDeathBirths
