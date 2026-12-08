/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import OpenConjectures.NumberTheory.OeisA105751.Statement

open OpenConjectures.NumberTheory.OeisA105751


example : a 0 = 0 := by norm_num [a]
example : a 1 = 1 := by norm_num [a, Finset.prod_range_succ]
example : a 2 = 3 := by norm_num [a, Finset.prod_range_succ, Complex.mul_im, Complex.mul_re]
example (h : splitPrimeValuationLimit) : ∀ᶠ n : ℕ in Filter.atTop,
    (1/2 : ℚ) < ((5-1 : ℚ) * (padicValInt 5 (a n) : ℚ))/(n:ℚ) := by
  exact (h 5 (by decide) (by decide)).eventually
    (eventually_gt_nhds (by norm_num : (1/2 : ℚ) < 1))
example : (3 : ℕ) % 4 ≠ 1 := by decide


example : a 4 = -40 := by
  norm_num [a, Finset.prod_range_succ, Complex.mul_im, Complex.mul_re]
