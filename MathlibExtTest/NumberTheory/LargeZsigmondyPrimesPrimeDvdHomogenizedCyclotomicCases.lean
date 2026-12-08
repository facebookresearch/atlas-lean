/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LargeZsigmondyPrimesPrimeDvdHomogenizedCyclotomicCases
import MathlibExt.NumberTheory.Cyclotomic.HomogenizedCyclotomic

/-!
# Tests for prime divisors of homogenized cyclotomic values

Concrete instances exercising each of the three cases of
`MetaMathlibExt.prime_dvd_homogenizedCyclotomic_cases`.
-/

namespace MathlibExtTest.NumberTheory.LargeZsigmondyPrimesPrimeDvdHomogenizedCyclotomicCases

open MetaMathlibExt
open Polynomial

private theorem phi3_five_two : homogenizedCyclotomic 3 (5 : ℤ) (2 : ℤ) = 39 := by
  have htot : Nat.totient 3 = 2 := by decide
  simp [homogenizedCyclotomic, htot, cyclotomic_three, Finset.sum_range_succ,
    coeff_X_pow, coeff_X, coeff_one]

theorem test_pow_two : (2 = 2 ∧ ∃ β, 1 ≤ β ∧ 2 = 2 ^ β) := by
  have hb : 0 < 3 := by decide
  have hba : 3 < 5 := by decide
  have hab : Nat.Coprime 5 3 := by decide
  have hn : 2 ≤ 2 := le_rfl
  have hp : Nat.Prime 2 := Nat.prime_two
  have hpΦ : (2 : ℤ) ∣ homogenizedCyclotomic 2 (5 : ℤ) (3 : ℤ) := by
    rw [homogenizedCyclotomic_two]
    decide
  have hk : 0 < 1 := by decide
  have hpk : (2 : ℤ) ∣ (5 : ℤ) ^ 1 - (3 : ℤ) ^ 1 := by decide
  have hkmin : ∀ m, 0 < m → m < 1 → ¬ (2 : ℤ) ∣ (5 : ℤ) ^ m - (3 : ℤ) ^ m := by
    intro m hm0 hmk _
    omega
  have h := prime_dvd_homogenizedCyclotomic_cases (a := 5) (b := 3) (n := 2) (p := 2)
    (k := 1) hb hba hab hn hp hpΦ hk hpk hkmin
  rcases h with h1 | h2 | h3
  · exact h1
  · exfalso
    have hle := h2.1
    omega
  · exfalso
    have hlt := h3.2.2.1
    omega

theorem test_primitive : (3 ≤ 7 ∧ 2 = 2 ∧
    IntegerSequence.IsPrimitivePrimeDivisor (fun m => (5 : ℤ) ^ m - (2 : ℤ) ^ m) 2 7) := by
  have hb : 0 < 2 := by decide
  have hba : 2 < 5 := by decide
  have hab : Nat.Coprime 5 2 := by decide
  have hn : 2 ≤ 2 := le_rfl
  have hp : Nat.Prime 7 := by decide
  have hpΦ : (7 : ℤ) ∣ homogenizedCyclotomic 2 (5 : ℤ) (2 : ℤ) := by
    rw [homogenizedCyclotomic_two]
    decide
  have hk : 0 < 2 := by decide
  have hpk : (7 : ℤ) ∣ (5 : ℤ) ^ 2 - (2 : ℤ) ^ 2 := by decide
  have hkmin : ∀ m, 0 < m → m < 2 → ¬ (7 : ℤ) ∣ (5 : ℤ) ^ m - (2 : ℤ) ^ m := by
    intro m hm0 hmk
    have hm1 : m = 1 := by omega
    rw [hm1]
    decide
  have h := prime_dvd_homogenizedCyclotomic_cases (a := 5) (b := 2) (n := 2) (p := 7)
    (k := 2) hb hba hab hn hp hpΦ hk hpk hkmin
  rcases h with h1 | h2 | h3
  · exfalso
    have heq := h1.1
    omega
  · exact h2
  · exfalso
    have hmem := h3.1
    have hdiv : ¬ (7 ∣ 2) := by decide
    have hnot : 7 ∉ Nat.primeFactors 2 := by
      simp [Nat.mem_primeFactors, hdiv]
    exact hnot hmem

theorem test_greatest : (3 ∈ Nat.primeFactors 3 ∧ (∀ r ∈ Nat.primeFactors 3, r ≤ 3) ∧
    2 < 3 ∧ (∃ β, 1 ≤ β ∧ 3 = 3 ^ β * 1) ∧
    padicValInt 3 (homogenizedCyclotomic 3 (5 : ℤ) (2 : ℤ)) = 1) := by
  have hb : 0 < 2 := by decide
  have hba : 2 < 5 := by decide
  have hab : Nat.Coprime 5 2 := by decide
  have hn : 2 ≤ 3 := by decide
  have hp : Nat.Prime 3 := by decide
  have hpΦ : (3 : ℤ) ∣ homogenizedCyclotomic 3 (5 : ℤ) (2 : ℤ) := by
    rw [phi3_five_two]
    decide
  have hk : 0 < 1 := by decide
  have hpk : (3 : ℤ) ∣ (5 : ℤ) ^ 1 - (2 : ℤ) ^ 1 := by decide
  have hkmin : ∀ m, 0 < m → m < 1 → ¬ (3 : ℤ) ∣ (5 : ℤ) ^ m - (2 : ℤ) ^ m := by
    intro m hm0 hmk _
    omega
  have h := prime_dvd_homogenizedCyclotomic_cases (a := 5) (b := 2) (n := 3) (p := 3)
    (k := 1) hb hba hab hn hp hpΦ hk hpk hkmin
  rcases h with h1 | h2 | h3
  · exfalso
    have heq := h1.1
    omega
  · exfalso
    have heq := h2.2.1
    omega
  · exact h3

end MathlibExtTest.NumberTheory.LargeZsigmondyPrimesPrimeDvdHomogenizedCyclotomicCases
