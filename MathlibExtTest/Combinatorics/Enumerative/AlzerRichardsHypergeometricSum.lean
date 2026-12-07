/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AlzerRichardsHypergeometricSum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open Finset MetaMathlibExt

-- For odd m = 5 all three terms contribute, including the term at the cutoff.
example :
    ∑ k ∈ range 3, ((5 - k).choose k : ℂ) * Ring.choose (5 : ℂ) (5 - k) /
      (2 ^ (2 * k) * Ring.choose ((k : ℂ) + 1) k) = 33 / 8 := by
  have h := sum_choose_mul_choose_div_choose_eq_hypergeometric3F2
    (m := 5) (by decide) (p := 1) (x := 0)
    (by intro j hj h; interval_cases j <;> norm_num)
    (by intro j hj h; interval_cases j <;> norm_num)
  norm_num [sum_range_succ, ascPochhammer_succ_eval, Nat.factorial] at h ⊢
  exact h

-- For m = 4, x = -3 is admissible and makes the prefactor vanish.
example :
    ∑ k ∈ range 3, ((4 - k).choose k : ℂ) * Ring.choose (1 : ℂ) (4 - k) /
      (2 ^ (2 * k) * Ring.choose (k : ℂ) k) = 0 := by
  have h := sum_choose_mul_choose_div_choose_eq_hypergeometric3F2
    (m := 4) (by decide) (p := 0) (x := -3)
    (by intro j hj h; interval_cases j <;> norm_num)
    (by intro j hj h; interval_cases j <;> norm_num)
  norm_num [ascPochhammer_succ_eval] at h
  exact h

-- At the even cutoff ν = m / 2, only k = ν survives and the ₂F₁ sum has one term.
example :
    ∑ k ∈ range 2, ((2 - k).choose k : ℂ) * ((2 - 1).choose (2 - k) : ℂ) /
      (2 ^ (2 * k) * Ring.choose ((k : ℂ) + 1) k) = 1 / 8 := by
  have h := sum_choose_mul_choose_div_choose_eq_hypergeometric2F1
    (m := 2) (ν := 1) (by decide) (by decide) (p := 1)
    (by intro j hj hmax; interval_cases j; norm_num)
  convert h using 1
  norm_num [sum_range_succ, ascPochhammer_succ_eval, Nat.factorial]

-- For odd m = 7 and ν = 2, both surviving terms contribute at the admissible p = -4.
example :
    ∑ k ∈ range 4, ((7 - k).choose k : ℂ) * ((7 - 2).choose (7 - k) : ℂ) /
      (2 ^ (2 * k) * Ring.choose ((k : ℂ) - 4) k) = -5 / 48 := by
  have h := sum_choose_mul_choose_div_choose_eq_hypergeometric2F1
    (m := 7) (ν := 2) (by decide) (by decide) (p := -4)
    (by intro j hj hmax; interval_cases j <;> norm_num)
  norm_num [sub_eq_add_neg, sum_range_succ, ascPochhammer_succ_eval, Nat.factorial] at h ⊢
  exact h

private noncomputable def shiftedSum (m : ℕ) (x : ℂ) : ℂ :=
  ∑ k ∈ range (m / 2 + 1), ((m - k).choose k : ℂ) * Ring.choose ((m : ℂ) + x) (m - k) /
    (2 ^ (2 * k) * Ring.choose ((k : ℂ) - m + 1 / 2 - x) k)

-- For m = 2 and x = 1 the two summands are 3 and -1/2.
example : shiftedSum 2 1 = 5 / 2 := by
  rw [shiftedSum, show (2 : ℕ) / 2 + 1 = 2 by decide, sum_range_succ, sum_range_one]
  norm_num [Nat.choose, Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, ascPochhammer_succ_eval, smul_eq_mul, Nat.factorial]

-- The even exceptional branch leaves just the last summand, 1/(4 · 1/2).
example : shiftedSum 2 (-1) = 1 / 2 := by
  rw [shiftedSum, show (2 : ℕ) / 2 + 1 = 2 by decide, sum_range_succ, sum_range_one]
  norm_num [Nat.choose, Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, ascPochhammer_succ_eval, smul_eq_mul, Nat.factorial]

-- The odd exceptional branch leaves just the last summand, 2/(4 · (-1/2)).
example : shiftedSum 3 (-1) = -1 := by
  rw [shiftedSum, show (3 : ℕ) / 2 + 1 = 2 by decide, sum_range_succ, sum_range_one]
  norm_num [Nat.choose, Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, ascPochhammer_succ_eval, smul_eq_mul, Nat.factorial]

-- A regular argument where an intermediate rising factorial `(x + 1)_k` would vanish:
-- for m = 4 and x = -1 the three summands are 0, -1/2 and 1/2.
example : shiftedSum 4 (-1) = 0 := by
  rw [shiftedSum, show (4 : ℕ) / 2 + 1 = 3 by decide, sum_range_succ, sum_range_succ, sum_range_one]
  norm_num [Nat.choose, Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, ascPochhammer_succ_eval, smul_eq_mul, Nat.factorial]

-- At m = 1 the lone term is 1 + x, including at x = 0.
example (x : ℂ) : shiftedSum 1 x = 1 + x := by
  rw [shiftedSum, show (1 : ℕ) / 2 + 1 = 1 by decide, sum_range_one]
  norm_num [Ring.choose_one_right]

-- Client: apply the public exceptional formula at m = 3.
example : shiftedSum 3 (-1) = -1 := by
  have hx : ∀ k : ℕ, k ≤ 3 / 2 → Ring.choose ((k : ℂ) - 3 + 1 / 2 - (-1)) k ≠ 0 := by
    intro k hk
    interval_cases k <;> norm_num [Ring.choose_one_right]
  have h := (sum_choose_mul_choose_div_choose_shifted (m := 3) (by decide) hx).2.2
    (by decide) (by norm_num)
  change shiftedSum 3 (-1) = _ at h
  rw [h]
  norm_num [Ring.choose_one_right]
