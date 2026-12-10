/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Log.GaudronRemondQuadraticRootBound

open Real

-- With `α = 2` and `β = 3` the positive root of `X² - 2X - 3` is `3`, so `M - 2 √M ≤ 3` gives
-- `M ≤ 9`.
example (M : ℝ) (hM : 0 ≤ M) (h : M - 2 * √M ≤ 3) : M ≤ 9 := by
  have key := GaudronRemond.le_of_sub_mul_sqrt_le (by norm_num) (by norm_num) hM h
  have hs : √(1 + (2 : ℝ) ^ 2 / (4 * 3)) = 2 / √3 := by
    rw [show (1 : ℝ) + 2 ^ 2 / (4 * 3) = 4 / 3 by norm_num, sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have h3 : √(3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
  have h30 : 0 < √(3 : ℝ) := sqrt_pos.2 (by norm_num)
  rw [hs] at key
  have : (3 : ℝ) * (2 / (2 * √3) + 2 / √3) ^ 2 = 9 := by
    field_simp
    nlinarith [h3]
  linarith

-- The bound is attained: `M = 9` satisfies `M - 2 √M = 3`.
example : (9 : ℝ) - 2 * √9 ≤ 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  norm_num
