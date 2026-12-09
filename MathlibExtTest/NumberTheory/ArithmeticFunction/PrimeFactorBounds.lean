/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.NumberTheory.ArithmeticFunction.PrimeFactorBounds

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

example {n : ℕ} (hn : n ≠ 0) {y : ℝ} (hy : 0 ≤ y)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → y ≤ (p : ℝ)) : y ^ Ω n ≤ (n : ℝ) :=
  pow_cardFactors_le_of_le_prime_dvd hn hy h

example {n : ℕ} (hn : n ≠ 0) {y : ℝ} (hy : 1 < y)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → y ≤ (p : ℝ)) :
    (n.primeFactorsList.length : ℝ) * Real.log y ≤ Real.log n := by
  have hy' : 0 < y := zero_lt_one.trans hy
  rw [← cardFactors_apply, ← Real.log_pow]
  exact Real.log_le_log (pow_pos hy' _) (pow_cardFactors_le_of_le_prime_dvd hn hy'.le h)

example : (3 : ℝ) ^ Ω 105 ≤ 105 := by
  refine pow_cardFactors_le_of_le_prime_dvd (by decide) (by norm_num) ?_
  intro p hp hd
  have hp₂ := hp.two_le
  have hne : p ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ 2 ∣ (105 : ℕ)) hd
  exact_mod_cast (show 3 ≤ p by omega)

example {y : ℝ} (hy : 0 ≤ y) : y ^ Ω 1 ≤ 1 := by
  refine pow_cardFactors_le_of_le_prime_dvd (by decide) hy ?_
  intro p hp hd
  exact (hp.ne_one (Nat.dvd_one.mp hd)).elim

example : (0 : ℝ) ^ Ω 105 ≤ 105 :=
  pow_cardFactors_le_of_le_prime_dvd (by decide) le_rfl fun p _ _ => Nat.cast_nonneg p

example : (¬ ∀ p : ℕ, p.Prime → p ∣ 8 → (3 : ℝ) ≤ (p : ℝ)) ∧ ¬ (3 : ℝ) ^ Ω 8 ≤ 8 := by
  constructor
  · intro h
    have h₂ := h 2 Nat.prime_two (by decide)
    norm_num at h₂
  · change ¬ (3 : ℝ) ^ Ω ((2 : ℕ) ^ 3) ≤ 8
    rw [cardFactors_apply_prime_pow Nat.prime_two]
    norm_num
