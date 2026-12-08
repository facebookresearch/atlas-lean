/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IncompleteExponentialSumNormIncompleteQuadraticSumLt
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the medium-length quadratic exponential sum estimate

Concrete examples cover the two length comparisons and the small-prime comparison.
-/

namespace MathlibExtTest.NumberTheory.IncompleteExponentialSumNormIncompleteQuadraticSumLt

open Complex Finset

example :
    ‖∑ x ∈ Icc (1 : ℕ) 100,
      exp (2 * Real.pi * I * ((-3 * x ^ 2 + 7 * x + (-5) : ℤ) : ℂ) / 1009)‖ <
      Real.sqrt ((2 / Real.pi) * 1009 * Real.log (16.6 * (100 : ℝ) ^ 2 / 1009)) := by
  have hB : Real.sqrt (1009 : ℝ) < 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  simpa only [Nat.cast_ofNat] using
    MetaMathlibExt.norm_incomplete_quadratic_sum_lt 1009 (by norm_num) (-3) 7 (-5)
      (by decide) 100 hB (by norm_num)

example :
    ‖∑ x ∈ Icc (1 : ℕ) 20,
      exp (2 * Real.pi * I * ((2 * x ^ 2 + (-7) * x + 3 : ℤ) : ℂ) / 101)‖ <
      Real.sqrt ((2 / Real.pi) * 101 * Real.log (16.6 * (20 : ℝ) ^ 2 / 101)) := by
  have hB : Real.sqrt (101 : ℝ) < 20 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  simpa only [Nat.cast_ofNat] using
    MetaMathlibExt.norm_incomplete_quadratic_sum_lt 101 (by norm_num) 2 (-7) 3
      (by decide) 20 hB (by norm_num)

example :
    ‖∑ x ∈ Icc (1 : ℕ) 15,
      exp (2 * Real.pi * I * ((-2 * x ^ 2 + 5 * x + (-7) : ℤ) : ℂ) / 43)‖ <
      Real.sqrt ((2 / Real.pi) * 43 * Real.log (16.6 * (15 : ℝ) ^ 2 / 43)) := by
  have hB : Real.sqrt (43 : ℝ) < 15 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  simpa only [Nat.cast_ofNat] using
    MetaMathlibExt.norm_incomplete_quadratic_sum_lt 43 (by norm_num) (-2) 5 (-7)
      (by decide) 15 hB (by norm_num)

end MathlibExtTest.NumberTheory.IncompleteExponentialSumNormIncompleteQuadraticSumLt
