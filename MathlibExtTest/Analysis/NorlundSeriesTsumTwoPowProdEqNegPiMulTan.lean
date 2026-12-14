/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.NorlundSeriesTsumTwoPowProdEqNegPiMulTan
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the Adegoke–Frontczak tangent series

We evaluate the series at the interior real parameters `1 / 4` and `-1 / 4`,
at the nonreal parameter `Complex.I / 4`, and at zero.

## References

* Kunle Adegoke and Robert Frontczak, *Series Associated with a Forgotten Identity of
  Nörlund*, INTEGERS 25 (2025), Article A18, Theorem 2.
-/

namespace MathlibExtTest.Analysis.NorlundSeriesTsumTwoPowProdEqNegPiMulTan

example :
    ∑' n : ℕ, (2 : ℂ) ^ (n + 1) / ((n : ℂ) + 1) *
        ∏ j ∈ Finset.range (n + 1),
          (2 * (1 / 4 : ℂ) - j) / (2 * (1 / 4 : ℂ) - (2 * j + 1)) =
      -(Real.pi : ℂ) := by
  have h := MetaMathlibExt.tsum_two_pow_prod_eq_neg_pi_mul_tan
    (z := (1 / 4 : ℂ)) (by norm_num) (by norm_num)
  simpa only [show (Real.pi : ℂ) * (1 / 4) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_tan, Real.tan_pi_div_four, Complex.ofReal_one, mul_one] using h

example :
    ∑' n : ℕ, (2 : ℂ) ^ (n + 1) / ((n : ℂ) + 1) *
        ∏ j ∈ Finset.range (n + 1),
          (2 * (-1 / 4 : ℂ) - j) / (2 * (-1 / 4 : ℂ) - (2 * j + 1)) =
      (Real.pi : ℂ) := by
  have h := MetaMathlibExt.tsum_two_pow_prod_eq_neg_pi_mul_tan
    (z := (-1 / 4 : ℂ)) (by norm_num) (by norm_num)
  simpa only [show (Real.pi : ℂ) * (-1 / 4) = -((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
    Complex.tan_neg, ← Complex.ofReal_tan, Real.tan_pi_div_four, Complex.ofReal_one,
    mul_neg, mul_one, neg_neg] using h

example :
    ∑' n : ℕ, (2 : ℂ) ^ (n + 1) / ((n : ℂ) + 1) *
        ∏ j ∈ Finset.range (n + 1),
          (2 * (Complex.I / 4) - j) / (2 * (Complex.I / 4) - (2 * j + 1)) =
      -(Real.pi : ℂ) * (Complex.tanh (Real.pi / 4) * Complex.I) := by
  have h := MetaMathlibExt.tsum_two_pow_prod_eq_neg_pi_mul_tan
    (z := Complex.I / 4) (by norm_num [Complex.div_re]) (by norm_num [Complex.div_re])
  simpa only [show (Real.pi : ℂ) * (Complex.I / 4) = (Real.pi / 4) * Complex.I by ring,
    Complex.tan_mul_I] using h

example :
    ∑' n : ℕ, (2 : ℂ) ^ (n + 1) / ((n : ℂ) + 1) *
        ∏ j ∈ Finset.range (n + 1),
          (2 * (0 : ℂ) - j) / (2 * (0 : ℂ) - (2 * j + 1)) = 0 := by
  simpa only [mul_zero, Complex.tan_zero] using
    MetaMathlibExt.tsum_two_pow_prod_eq_neg_pi_mul_tan (z := 0) (by norm_num) (by norm_num)

end MathlibExtTest.Analysis.NorlundSeriesTsumTwoPowProdEqNegPiMulTan
