/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.LucasnomialSum
import MathlibExt.NumberTheory.LucasTriangularSquareDifference
import MathlibExt.NumberTheory.PellNumberRecurrence

/-! # Tests for weighted identities of squared Lucas triangular numbers -/

open MetaMathlibExt

-- At n = 1 both triangular terms are nonzero. The left side is 4 - 1 and the right is 3.
example (P : LucasParameters) (hs : P.s = 1) (ht : P.t = 1) :
    lucasnomial P (1 + 2) 2 ^ 2 - P.t ^ 2 * lucasnomial P (1 + 1) 2 ^ 2 =
      (lucasBracket P (1 + 2) + P.t * lucasBracket P 1) / P.s * lucasBracket P (1 + 1) ^ 3 := by
  obtain ⟨h₀, h₁⟩ := lucasBracket_zero_one P
  have h₂ : lucasBracket P (1 + 1) = 1 := by
    simpa only [zero_add, hs, ht, h₀, h₁, one_mul, add_zero] using lucasBracket_add_two P 0
  have h₃ : lucasBracket P (1 + 2) = 2 := by
    rw [lucasBracket_add_two P 1, h₂, h₁, hs, ht]
    norm_num
  rw [lucasnomial_succ_two P 2, lucasnomial_succ_two P 1, h₃, h₂, h₁, hs, ht]
  norm_num

example (P : LucasParameters) :
    lucasnomial P (0 + 2) 2 ^ 2 - P.t ^ 2 * lucasnomial P (0 + 1) 2 ^ 2 =
      (lucasBracket P (0 + 2) + P.t * lucasBracket P 0) / P.s * lucasBracket P (0 + 1) ^ 3 :=
  lucasTriangular_sq_sub_sq P 0

private lemma brackets_at_two (P : LucasParameters) (hs : P.s = 2) (ht : P.t = 2) :
    lucasBracket P 0 = 0 ∧ lucasBracket P 1 = 1 ∧ lucasBracket P 2 = 2 ∧ lucasBracket P 3 = 6 := by
  obtain ⟨h₀, h₁⟩ := lucasBracket_zero_one P
  have h₂ : lucasBracket P 2 = 2 := by
    have h := lucasBracket_add_two P 0
    norm_num [hs, ht, h₀, h₁] at h
    exact h
  have h₃ : lucasBracket P 3 = 6 := by
    have h := lucasBracket_add_two P 1
    norm_num [hs, ht, h₁, h₂] at h
    exact h
  exact ⟨h₀, h₁, h₂, h₃⟩

-- Nonunit parameters detect both a missing square on t and a missing division by s.
example (P : LucasParameters) (hs : P.s = 2) (ht : P.t = 2) :
    lucasnomial P 3 2 ^ 2 - P.t ^ 2 * lucasnomial P 2 2 ^ 2 = 32 ∧
      (lucasBracket P 3 + P.t * lucasBracket P 1) / P.s * lucasBracket P 2 ^ 3 = 32 := by
  obtain ⟨_, h₁, h₂, h₃⟩ := brackets_at_two P hs ht
  constructor
  · have h₃₂ := lucasnomial_succ_two P 2
    have h₂₂ := lucasnomial_succ_two P 1
    norm_num [h₁, h₂, h₃] at h₃₂ h₂₂
    norm_num [h₃₂, h₂₂, ht]
  · norm_num [hs, ht, h₁, h₂, h₃]

-- At n = 2 the nonunit weight is 4, so the left side is 4 + 32 and the right side is 6².
example (P : LucasParameters) (hs : P.s = 2) (ht : P.t = 2) :
    (∑ k ∈ Finset.Icc 1 2, P.t ^ (2 * (2 - k)) *
      ((lucasBracket P (k + 1) + P.t * lucasBracket P (k - 1)) / P.s) * lucasBracket P k ^ 3) =
        36 ∧ lucasnomial P 3 2 ^ 2 = 36 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := brackets_at_two P hs ht
  constructor
  · norm_num [Finset.sum_Icc_succ_top, hs, ht, h₀, h₁, h₂, h₃]
  · norm_num [lucasnomial_succ_two P 2, h₂, h₃]

example (P : LucasParameters) :
    (∑ k ∈ Finset.Icc 1 2, P.t ^ (2 * (2 - k)) *
      ((lucasBracket P (k + 1) + P.t * lucasBracket P (k - 1)) / P.s) * lucasBracket P k ^ 3) =
      lucasnomial P 3 2 ^ 2 :=
  sum_cubes_eq_lucasTriangular_sq P 2

-- At n = 2 the Fibonacci summands are 1 and 3, and the product of squares is 4.
example : (∑ k ∈ Finset.Icc 1 2, (Nat.fib (k + 1) + Nat.fib (k - 1)) * Nat.fib k ^ 3) = 4 ∧
    Nat.fib 2 ^ 2 * Nat.fib 3 ^ 2 = 4 := by
  norm_num [Finset.sum_Icc_succ_top, Nat.fib_add_two]

-- Pell terms 0, 1, 2, 5 give 2 + 48 = 50; the factor of 1/2 is essential.
example : (∑ k ∈ Finset.Icc 1 2,
        ((pellNumber (k + 1) + pellNumber (k - 1)) * pellNumber k ^ 3 : ℚ)) = 50 ∧
    (1 / 2 * pellNumber 2 ^ 2 * pellNumber 3 ^ 2 : ℚ) = 50 := by
  have h₂ := pellNumber_succ_succ 0
  have h₃ := pellNumber_succ_succ 1
  norm_num [pellNumber_initial.1, pellNumber_initial.2] at h₂
  norm_num [pellNumber_initial.1, pellNumber_initial.2, h₂] at h₃
  norm_num [Finset.sum_Icc_succ_top, pellNumber_initial.1, pellNumber_initial.2, h₂, h₃]

-- Jacobsthal terms 0, 1, 1, 3 give the weighted sum 4 + 5 = 9.
example (J : LucasSequenceParams) (hp : J.p = 1) (hq : J.q = -2) :
    (∑ k ∈ Finset.Icc 1 2, 4 ^ (2 - k) * (lucasU J (k + 1) + 2 * lucasU J (k - 1)) *
      lucasU J k ^ 3) = 9 ∧ lucasU J 2 ^ 2 * lucasU J 3 ^ 2 = 9 := by
  have h₂ := lucasU_add_two J 0
  have h₃ := lucasU_add_two J 1
  norm_num [hp, hq, lucasU_zero, lucasU_one] at h₂
  norm_num [hp, hq, lucasU_one, h₂] at h₃
  norm_num [Finset.sum_Icc_succ_top, lucasU_zero, lucasU_one, h₂, h₃]

-- The first Mersenne summand is weighted by 4, giving 12 + 135 = 147.
example : (∑ k ∈ Finset.Icc 1 2, (4 ^ (2 - k) * (2 ^ k + 1) * (2 ^ k - 1) ^ 3 : ℚ)) = 147 ∧
    (1 / 3 * (2 ^ 2 - 1) ^ 2 * (2 ^ 3 - 1) ^ 2 : ℚ) = 147 := by
  norm_num [Finset.sum_Icc_succ_top]

-- Negative q is allowed: for q = -2 the summands are 4 and 5.
example : (∑ k ∈ Finset.Icc 1 2, (-2 : ℝ) ^ (2 * (2 - k)) *
        ((1 - (-2) ^ (2 * k)) / (1 - (-2) ^ 2)) * ((1 - (-2) ^ k) / (1 - (-2))) ^ 2) = 9 ∧
    (((1 - (-2) ^ 3) * (1 - (-2) ^ 2) / ((1 - (-2)) * (1 - (-2) ^ 2))) : ℝ) ^ 2 = 9 := by
  norm_num [Finset.sum_Icc_succ_top]

-- At q = 0 all but the last summand vanish; the last has weight 0^0 = 1.
example : (∑ k ∈ Finset.Icc 1 2, (0 : ℝ) ^ (2 * (2 - k)) *
        ((1 - 0 ^ (2 * k)) / (1 - 0 ^ 2)) * ((1 - 0 ^ k) / (1 - 0)) ^ 2) = 1 ∧
    (((1 - 0 ^ 3) * (1 - 0 ^ 2) / ((1 - 0) * (1 - 0 ^ 2))) : ℝ) ^ 2 = 1 := by
  norm_num [Finset.sum_Icc_succ_top]

example : (∑ k ∈ Finset.Icc 1 4, (Nat.fib (k + 1) + Nat.fib (k - 1)) * Nat.fib k ^ 3) =
    Nat.fib 4 ^ 2 * Nat.fib 5 ^ 2 :=
  (sum_cubes_specializations 4).1

section

open PowerSeries

private noncomputable def squaredTriangularSeries (P : LucasParameters) : PowerSeries ℝ :=
  mk fun n => if n = 0 then 0 else lucasnomial P (n + 1) 2 ^ 2

private noncomputable def squareDenominator (t a b : ℝ) : PowerSeries ℝ :=
  (1 - C (t ^ 2) * X) * (1 - C (b ^ 4) * X) *
    ∏ k ∈ Finset.range 4, (1 - C (a ^ (4 - k) * b ^ k) * X)

private theorem coeff_squaredTriangularSeries (P : LucasParameters) (n : ℕ) :
    coeff n (squaredTriangularSeries P) =
      (lucasBracket P (n + 1) * lucasBracket P n / lucasBracket P 2) ^ 2 := by
  rw [squaredTriangularSeries, coeff_mk, lucasnomial_succ_two]
  by_cases h : n = 0
  · subst n
    simp [(lucasBracket_zero_one P).1]
  · rw [ite_eq_right h]

private theorem coeff_mul_C_mul_X_pow (f : PowerSeries ℝ) (a : ℝ) (n j : ℕ) :
    coeff n (f * (C a * X ^ j)) = if j ≤ n then coeff (n - j) f * a else 0 := by
  rw [← mul_assoc, coeff_mul_X_pow']
  simp only [coeff_mul_C]

private theorem lucasBracket_eq_two_pow_sub_one (P : LucasParameters) (hs : P.s = 3)
    (ht : P.t = -2) (j : ℕ) : lucasBracket P j = 2 ^ j - 1 := by
  induction j with
  | zero => simp [(lucasBracket_zero_one P).1]
  | succ j ih =>
    rw [lucasBracket_succ_of_roots P (x := 1) (y := 2) (by rw [hs]; norm_num)
      (by rw [ht]; norm_num), ih, pow_succ]
    ring

-- For distinct roots 2 and 1, the brackets are 2^n - 1. Convolution of the
-- squared terms with the six denominator factors gives [0, 1, 14, -56, -64, 0, 0, 0].
example (P : LucasParameters) (hs : P.s = 3) (ht : P.t = -2) (n : ℕ) (hn : n < 8) :
    coeff n (squaredTriangularSeries P * squareDenominator P.t 2 1) =
      if n = 1 then 1 else if n = 2 then 14 else if n = 3 then -56 else
        if n = 4 then -64 else 0 := by
  have hD : squareDenominator P.t 2 1 = C 1 * X ^ 0 + C (-35) * X ^ 1 + C 434 * X ^ 2 +
      C (-2480) * X ^ 3 + C 6944 * X ^ 4 + C (-8960) * X ^ 5 + C 4096 * X ^ 6 := by
    norm_num [squareDenominator, ht, Finset.prod_range_succ, map_neg, map_ofNat]
    ring
  rw [hD]
  interval_cases n <;>
    simp only [mul_add, map_add, coeff_mul_C_mul_X_pow] <;>
    norm_num [coeff_squaredTriangularSeries, lucasBracket_eq_two_pow_sub_one P hs ht]

-- For the repeated root 1 the brackets are n, and the denominator is (1 - X)^6.
-- The first eight coefficients of the product are [0, 1, 3, -3, -1, 0, 0, 0].
example (P : LucasParameters) (hs : P.s = 2) (ht : P.t = -1) (n : ℕ) (hn : n < 8) :
    coeff n (squaredTriangularSeries P * squareDenominator P.t 1 1) =
      if n = 1 then 1 else if n = 2 then 3 else if n = 3 then -3 else if n = 4 then -1 else 0 := by
  have hB (j : ℕ) : lucasBracket P j = (j : ℝ) := by
    induction j with
    | zero => simp [(lucasBracket_zero_one P).1]
    | succ j ih =>
      rw [lucasBracket_succ_of_roots P (x := 1) (y := 1) (by rw [hs]; norm_num)
        (by rw [ht]; norm_num), ih]
      simp
  have hD : squareDenominator P.t 1 1 = C 1 * X ^ 0 + C (-6) * X ^ 1 + C 15 * X ^ 2 +
      C (-20) * X ^ 3 + C 15 * X ^ 4 + C (-6) * X ^ 5 + C 1 * X ^ 6 := by
    norm_num [squareDenominator, ht, Finset.prod_range_succ, map_neg, map_ofNat]
    ring
  rw [hD]
  interval_cases n <;>
    simp only [mul_add, map_add, coeff_mul_C_mul_X_pow] <;>
    norm_num [coeff_squaredTriangularSeries, hB]

example (P : LucasParameters) (hs : P.s = 3) (ht : P.t = -2) :
    coeff 4 (squaredTriangularSeries P * squareDenominator P.t 2 1) = -64 := by
  rw [squaredTriangularSeries, squareDenominator,
    lucasTriangular_sq_generatingFunction P 2 1 (by rw [hs]; norm_num) (by rw [ht]; norm_num)]
  have h₂ : lucasBracket P 4 * 2 - 2 ^ 4 = 14 := by
    norm_num [lucasBracket_eq_two_pow_sub_one P hs ht]
  have h₃ : lucasBracket P 3 * 2 ^ 3 * 1 ^ 3 = 56 := by
    norm_num [lucasBracket_eq_two_pow_sub_one P hs ht]
  have h₄ : lucasBracket P 3 * 2 ^ 7 * 1 ^ 3 - lucasBracket P 4 * 2 ^ 6 * 1 ^ 3 = -64 := by
    norm_num [lucasBracket_eq_two_pow_sub_one P hs ht]
  simp only [h₂, h₃, h₄, map_add, map_sub, coeff_C_mul_X_pow, coeff_X]
  norm_num

end
