/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EulerLucasBinomialSum

namespace MathlibExt.NumberTheory.FiniteSumsFibLucasWanted

open Finset MetaMathlibExt

-- At m = 2 the three outer contributions are 5/2, √5, and 1/2.
example :
    (∑ n ∈ range (2 + 1), ∑ k ∈ range (n + 1),
      (Real.sqrt 5 / 2) ^ (k + 2 - n) * (n.choose k : ℝ) * ((2 : ℕ).choose n : ℝ) *
        (eulerSecNumber k : ℝ) * (lucasNumber (n - k) : ℝ)) = 3 + Real.sqrt 5 := by
  calc
    _ = ∑ n ∈ range (2 + 1), (Real.sqrt 5 / 2) ^ (2 - n) * ((2 : ℕ).choose n : ℝ) *
        (2 / (2 : ℝ) ^ n) := by
      refine sum_congr rfl fun n hn ↦ ?_
      rw [← sum_choose_eulerSec_lucas, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      have hn' := mem_range_succ_iff.mp hn
      rw [show k + 2 - n = k + (2 - n) by omega, pow_add]
      ring
    _ = _ := by
      norm_num [sum_range_succ, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      ring

-- Compute the right-hand side without using the double-sum identity.
example : 2 * fibAlpha ^ 2 = 3 + Real.sqrt 5 := by
  rw [fibAlpha_eq_goldenRatio, Real.goldenRatio_sq, Real.goldenRatio]
  ring

example :
    (∑ n ∈ range (2 + 1), ∑ k ∈ range (n + 1),
      (Real.sqrt 5 / 2) ^ (k + 2 - n) * (n.choose k : ℝ) * ((2 : ℕ).choose n : ℝ) *
        (eulerSecNumber k : ℝ) * (lucasNumber (n - k) : ℝ)) = 2 * fibAlpha ^ 2 :=
  sum_eulerSec_lucas_eq_two_fibAlpha_pow 2

end MathlibExt.NumberTheory.FiniteSumsFibLucasWanted
