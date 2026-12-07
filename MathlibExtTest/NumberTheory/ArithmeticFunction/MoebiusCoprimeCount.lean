/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.MoebiusCoprimeCount

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

example : (∑ d ∈ (6 : ℕ).divisors, if d ∣ 5 then μ d else 0) = 1 := by
  rw [sum_ite_dvd_moebius_eq_ite_coprime (P := 6) (q := 5) (by decide)]
  decide

example : (∑ d ∈ (6 : ℕ).divisors, if d ∣ 4 then μ d else 0) = 0 := by
  rw [sum_ite_dvd_moebius_eq_ite_coprime (P := 6) (q := 4) (by decide)]
  decide

example : (∑ d ∈ (6 : ℕ).divisors, μ d * (((Finset.range 12).filter
    fun q ↦ d ∣ q).card : ℤ)) = 4 := by
  rw [← card_filter_coprime_eq_sum_moebius_multiples (Finset.range 12) (P := 6) (by decide)]
  decide

example : (∑ d ∈ (6 : ℕ).divisors, μ d * (((∅ : Finset ℕ).filter
    fun q ↦ d ∣ q).card : ℤ)) = 0 := by
  rw [← card_filter_coprime_eq_sum_moebius_multiples ∅ (P := 6) (by decide)]
  simp

example (s : Finset ℕ) : (∑ d ∈ (1 : ℕ).divisors, μ d *
    ((s.filter fun q ↦ d ∣ q).card : ℤ)) = s.card := by
  rw [← card_filter_coprime_eq_sum_moebius_multiples s (P := 1) (by decide)]
  simp

-- At modulus zero the sum is empty, but 1 is coprime to 0.
example : (∑ d ∈ (0 : ℕ).divisors, if d ∣ 1 then μ d else 0) ≠
    (if (0 : ℕ).Coprime 1 then (1 : ℤ) else 0) := by
  simp

example : ((({1} : Finset ℕ).filter (Nat.Coprime 0)).card : ℤ) ≠
    ∑ d ∈ (0 : ℕ).divisors, μ d * ((({1} : Finset ℕ).filter fun q ↦ d ∣ q).card : ℤ) := by
  simp
