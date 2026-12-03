/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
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
