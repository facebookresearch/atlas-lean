/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.Partition.GeneralizedCubicPartitionCongruences

/-! # Tests for `GeneralizedCubicPartitionCongruences` -/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.GeneralizedCubicPartitionCongruences

open MetaMathlibExt

private lemma coeff_one_qEulerProduct_two : PowerSeries.coeff 1 (qEulerProduct 2) = 0 := by
  rw [qEulerProduct_eq_expand 2 two_ne_zero]
  exact PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ (by decide)

private lemma coeff_one_qEulerProduct_two_pow (k : ℕ) :
    PowerSeries.coeff 1 (qEulerProduct 2 ^ k) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
      simp [Finset.Nat.antidiagonal_zero, ih, coeff_one_qEulerProduct_two]

private lemma generalizedCubicPartitionCount_one (c : ℕ) :
    generalizedCubicPartitionCount c 1 = 1 := by
  have h := congrArg (PowerSeries.coeff 1) (generalizedCubicPartitionCount_generatingFunction c)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ] at h
  have h01 : PowerSeries.coeff 0 (qEulerProduct 1 * qEulerProduct 2 ^ (c - 1)) = 1 := by
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow,
      constantCoeff_qEulerProduct (le_refl 1),
      constantCoeff_qEulerProduct (by norm_num : 1 ≤ 2), one_pow, one_mul]
  have h11 : PowerSeries.coeff 1 (qEulerProduct 1 * qEulerProduct 2 ^ (c - 1)) = -1 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, zero_add,
      PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      constantCoeff_qEulerProduct (le_refl 1),
      constantCoeff_qEulerProduct (by norm_num : 1 ≤ 2),
      one_pow, mul_one, qEulerProduct_one, coeff_pentagonalSeries_one,
      coeff_one_qEulerProduct_two_pow, mul_zero, zero_add]
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, zero_add,
    PowerSeries.coeff_mk, PowerSeries.coeff_one, one_ne_zero, ↓reduceIte,
    generalizedCubicPartitionCount_zero, h01, h11, one_mul] at h
  omega

-- Positive tests for the Amdeberhan–Sellers–Singh congruences modulo 7 and 11.
example : (7 : ℤ) ∣ generalizedCubicPartitionCount 3 4 ∧
    (11 : ℤ) ∣ generalizedCubicPartitionCount 5 10 :=
  generalizedCubicPartitionCount_seven_eleven 0

example : (7 : ℤ) ∣ generalizedCubicPartitionCount 3 18 ∧
    (11 : ℤ) ∣ generalizedCubicPartitionCount 5 32 :=
  generalizedCubicPartitionCount_seven_eleven 2

-- Positive tests for the prime family p ≡ 3, 7 (mod 8) with p ≥ 7.
example : (7 : ℤ) ∣ generalizedCubicPartitionCount 1 26 :=
  generalizedCubicPartitionCount_prime_three_seven_mod_eight
    Nat.prime_seven (by decide) (Or.inr rfl) 0

example : (11 : ℤ) ∣ generalizedCubicPartitionCount 5 65 :=
  generalizedCubicPartitionCount_prime_three_seven_mod_eight
    (by decide) (by decide) (Or.inl rfl) 0

example : (19 : ℤ) ∣ generalizedCubicPartitionCount 13 214 :=
  generalizedCubicPartitionCount_prime_three_seven_mod_eight
    (by decide) (by decide) (Or.inl rfl) 1

-- Negative tests: omitting the arithmetic-progression shifts breaks divisibility.
example : ¬ ((7 : ℤ) ∣ generalizedCubicPartitionCount 3 0) := by
  rw [generalizedCubicPartitionCount_zero]
  norm_num

example : ¬ ((11 : ℤ) ∣ generalizedCubicPartitionCount 5 0) := by
  rw [generalizedCubicPartitionCount_zero]
  norm_num

example : ¬ ((7 : ℤ) ∣ generalizedCubicPartitionCount 3 1) := by
  rw [generalizedCubicPartitionCount_one]
  norm_num

example : ¬ ((11 : ℤ) ∣ generalizedCubicPartitionCount 5 1) := by
  rw [generalizedCubicPartitionCount_one]
  norm_num

-- Edge-case test: below the lower bound p ≥ 7 (p = 3), the formula fails without shift.
example : ¬ ((3 : ℤ) ∣ generalizedCubicPartitionCount (3 - 6) 0) := by
  rw [generalizedCubicPartitionCount_zero]
  norm_num

end MathlibExtTest.Combinatorics.Enumerative.Partition.GeneralizedCubicPartitionCongruences
