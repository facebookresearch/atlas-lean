/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.LSeries.OesterleEulerFactorBound

/-!
# Tests for the lower bound of the Euler factor `G_p(1)`
-/

@[expose] public section

namespace MathlibExtTest.NumberTheory.LSeries.OesterleEulerFactorBound

/-- At `p = 5` and `a = -4`, `|G_5(1)|/(1 + 1/5) ≥ 1 - ⌊2√5⌋/6`. -/
example : 1 - (⌊2 * Real.sqrt 5⌋ : ℝ) / ((5 : ℕ) + 1) ≤
    ‖(fun s : ℂ => 1 + ((-4 : ℤ) : ℂ) * ((5 : ℕ) : ℂ) ^ (-s) + ((5 : ℕ) : ℂ) ^ (1 - 2 * s)) 1‖ /
      (1 + ((5 : ℕ) : ℝ)⁻¹) := by
  refine (MetaMathlibExt.oesterle_eulerFactor_norm_div_ge 5 Nat.prime_five).2 (-4) ?_
  have h : (2 : ℝ) ≤ Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by norm_num)
  push_cast
  rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

end MathlibExtTest.NumberTheory.LSeries.OesterleEulerFactorBound
