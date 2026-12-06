/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.DigitSumArithPowPartialSum
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Tactic.NormNum

/-! # Tests for weighted digit sums and partial sums of iterated digit-sum convolutions -/

open MetaMathlibExt Filter Asymptotics Real

private theorem floor_seven_halves : ⌊(7 / 2 : ℝ)⌋₊ = 3 :=
  (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)

-- The binary square and cube give different sums; the cutoff is not an integer.
example : ∑ n ∈ Finset.Icc 1 ⌊(7 / 2 : ℝ)⌋₊, ((digitSumArith 2 ^ 2) n : ℝ) = 7 := by
  rw [floor_seven_halves, ← Nat.cast_sum]
  have h : (∑ n ∈ Finset.Icc 1 3, (digitSumArith 2 ^ 2) n) = 7 := by
    simp_rw [digitSumArith_sq_apply]
    decide
  exact_mod_cast h

example : ∑ n ∈ Finset.Icc 1 ⌊(7 / 2 : ℝ)⌋₊, ((digitSumArith 2 ^ 3) n : ℝ) = 10 := by
  rw [floor_seven_halves, ← Nat.cast_sum]
  have hc (n : ℕ) : (digitSumArith 2 ^ 3) n =
      ∑ x ∈ n.divisorsAntidiagonal, (digitSumArith 2 ^ 2) x.1 * digitSumArith 2 x.2 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, ArithmeticFunction.mul_apply]
  have h : (∑ n ∈ Finset.Icc 1 3, (digitSumArith 2 ^ 3) n) = 10 := by
    simp_rw [hc, digitSumArith_sq_apply, digitSumArith_apply]
    decide
  exact_mod_cast h

-- The first recurrence step gives the binomial factor 1/20, in addition to 1/(2 log 2).
example : digitConvolutionCoeff 2 3 = digitConvolutionCoeff 2 2 * (1 / (2 * log 2)) * (1 / 20) := by
  rw [digitConvolutionCoeff_succ 2 (by decide : 2 ≤ 2)]
  norm_num [Finset.sum_range_succ, Nat.choose]

-- API check: the cube has log powers 5 and 4 in the main term and error, respectively.
example : (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((digitSumArith 2 ^ 3) n : ℝ) -
    digitConvolutionCoeff 2 3 * x * log x ^ 5) =O[atTop] (fun x => x * log x ^ 4) :=
  digitSumArith_pow_partialSum_isBigO 2 (by decide) 3 (by decide)

-- In binary the digit sums at 1, 2, 3 are 1, 1, 2; n = 1 has zero logarithmic weight.
example : (∑ n ∈ Finset.Icc 1 ⌊(7 / 2 : ℝ)⌋₊, ((Nat.digits 2 n).sum : ℝ) / n * log n ^ 2) =
    log 2 ^ 2 / 2 + (2 / 3) * log 3 ^ 2 := by
  rw [floor_seven_halves, show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide]
  rw [Finset.sum_insert (by decide : (1 : ℕ) ∉ {2, 3}),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ {3}), Finset.sum_singleton]
  norm_num [show (Nat.digits 2 1).sum = 1 by decide, show (Nat.digits 2 2).sum = 1 by decide,
    show (Nat.digits 2 3).sum = 2 by decide, log_one, div_mul_eq_mul_div]

-- At x = 1 the one summand and the main term both vanish.
example : (∑ n ∈ Finset.Icc 1 ⌊(1 : ℝ)⌋₊, ((Nat.digits 2 n).sum : ℝ) / n * log n ^ 2) -
    ((2 : ℝ) - 1) * log 1 ^ (2 + 2 : ℕ) / (2 * (2 + 2) * log 2) = 0 := by
  norm_num [Finset.Icc_self, log_one]

-- API check at a positive logarithmic exponent.
example : (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Nat.digits 2 n).sum : ℝ) / n * log n ^ 2 -
    ((2 : ℝ) - 1) * log x ^ (2 + 2 : ℕ) / (2 * (2 + 2) * log 2)) =O[atTop]
    (fun x => log x ^ (2 + 1 : ℕ)) :=
  digitSum_reciprocal_log_pow_sum_isBigO 2 (by decide) 2 (by decide)
