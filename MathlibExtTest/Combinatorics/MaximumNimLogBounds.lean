/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.MaximumNimLogBounds
import Mathlib.Tactic.NormNum

open MetaMathlibExt

-- At k = 2, n = 3 the logarithms round to 1 and 2, respectively.
private theorem floor_lower_log : Nat.floor (Real.logb 2 ((3 + 1) / 2)) = 1 := by
  rw [show ((3 + 1) / 2 : ℝ) = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]
  exact Nat.floor_one

private theorem ceil_upper_log : Nat.ceil (Real.logb 2 3) = 2 := by
  apply (Nat.ceil_eq_iff (by decide : (2 : ℕ) ≠ 0)).2
  constructor
  · rw [show (2 - 1 : ℕ) = 1 by decide, Nat.cast_one,
      ← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  · apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 3)).mpr
    rw [Real.rpow_natCast]
    norm_num

-- Check both inequalities from the one-step public bounds, not the theorem under test.
example : Nat.iterate (maximumNimH 2) (Nat.floor (Real.logb 2 ((3 + 1) / 2))) 1 ≤ 3 ∧
    3 ≤ Nat.iterate (maximumNimH 2) (Nat.ceil (Real.logb 2 3)) 1 := by
  rw [floor_lower_log, ceil_upper_log]
  constructor
  · have h := (maximumNimH_iterate_bounds 2 (by decide)).2.2 1
    norm_num at h
    exact_mod_cast h.2
  · simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    have h₁ := (maximumNimH_succ_le 2 1 (by decide)).2
    have h₂ := (maximumNimH_succ_le 2 (maximumNimH 2 1) (by decide)).2
    omega

-- Client use with the original logarithm expressions.
example :
    let v : ℝ := Real.log 3 / (Real.log 2 - Real.log (2 - 1))
    let w : ℝ := (Real.log (3 + 1) - Real.log 2) / (Real.log 2 - Real.log (2 - 1))
    Nat.iterate (maximumNimH 2) (Nat.floor w) 1 ≤ 3 ∧
      3 ≤ Nat.iterate (maximumNimH 2) (Nat.ceil v) 1 := by
  convert maximumNimH_iterate_floor_le_mul_le_iterate_ceil 2 3 (by decide) (by decide)
