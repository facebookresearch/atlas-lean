/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AlzerRichardsOddBinomialSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Finset MetaMathlibExt

private noncomputable def oddSum (m : ℕ) (x : ℂ) : ℂ :=
  ∑ k ∈ range (m / 2 + 1), ((m - k).choose k : ℂ) * Ring.choose ((m : ℂ) + x) (m - k) /
    (2 ^ (2 * k) * Ring.choose ((k : ℂ) - m / 2 - 1) k)

-- Four summands, with no vanishing generalized binomials at the regular argument.
example : oddSum 7 3 = 60 := by
  have h := (sum_choose_mul_choose_div_choose_of_odd (m := 7) (by decide) 3).1 (by norm_num)
  change oddSum 7 3 = _ at h
  rw [h, show (3 : ℂ) + (7 : ℕ) = ((10 : ℕ) : ℂ) by norm_num, Ring.choose_natCast]
  norm_num [Nat.choose]

-- Another regular argument, but a zero of the binomial polynomial.
example : oddSum 7 (-1) = 0 := by
  have h := (sum_choose_mul_choose_div_choose_of_odd (m := 7) (by decide) (-1)).1 (by norm_num)
  change oddSum 7 (-1) = _ at h
  rw [h, show (-1 : ℂ) + (7 : ℕ) = ((6 : ℕ) : ℂ) by norm_num, Ring.choose_natCast,
    Nat.choose_eq_zero_of_lt (by decide : 6 < 7)]
  simp

-- At the exceptional argument the quotient from the regular formula does not apply.
example : oddSum 5 (-2) = 1 / 10 := by
  have h := (sum_choose_mul_choose_div_choose_of_odd (m := 5) (by decide) (-2)).2 (by norm_num)
  change oddSum 5 (-2) = _ at h
  have hc : Ring.choose (5 / 2 : ℂ) 2 = 15 / 8 := by
    have hstep := Ring.choose_smul_choose (5 / 2 : ℂ) (n := 2) (k := 1) (by decide)
    norm_num [nsmul_eq_mul, Ring.choose_one_right, Nat.choose] at hstep
    linear_combination hstep / 2
  rw [h]
  norm_num [hc]

-- An odd half-index contributes a negative exceptional value.
example : oddSum 3 (-1) = -1 / 3 := by
  have h := (sum_choose_mul_choose_div_choose_of_odd (m := 3) (by decide) (-1)).2 (by norm_num)
  change oddSum 3 (-1) = _ at h
  rw [h]
  norm_num [Ring.choose_one_right]

-- The smallest odd parameter has an empty falling-factorial tail.
example : oddSum 1 0 = 1 := by
  have h := (sum_choose_mul_choose_div_choose_of_odd (m := 1) (by decide) 0).2 (by norm_num)
  change oddSum 1 0 = _ at h
  rw [h]
  norm_num

-- Directly evaluate both summands at the exceptional argument.
example : oddSum 3 (-1) = -1 / 3 := by
  rw [oddSum, show (3 : ℕ) / 2 + 1 = 2 by norm_num, sum_range_succ, sum_range_one,
    show ((3 : ℕ) : ℂ) + -1 = ((2 : ℕ) : ℂ) by norm_num, Ring.choose_natCast, Ring.choose_natCast]
  norm_num [Ring.choose_one_right, Nat.choose]

-- Directly evaluate the same two summands at a regular argument.
example : oddSum 3 1 = 2 := by
  rw [oddSum, show (3 : ℕ) / 2 + 1 = 2 by norm_num, sum_range_succ, sum_range_one,
    show ((3 : ℕ) : ℂ) + 1 = ((4 : ℕ) : ℂ) by norm_num, Ring.choose_natCast, Ring.choose_natCast]
  norm_num [Ring.choose_one_right, Nat.choose]

-- For m = 1 the single summand is 1 + x for every complex x.
example (x : ℂ) : oddSum 1 x = 1 + x := by
  rw [oddSum, show (1 : ℕ) / 2 + 1 = 1 by norm_num, sum_range_one]
  norm_num [Ring.choose_one_right]
