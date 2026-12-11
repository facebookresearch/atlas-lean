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

theorem test_pow_two : (2 = 2 ∧ ∃ β, 1 ≤ β ∧ 4 = 2 ^ β) := by
  have hb : 0 < 1 := by decide
  have hba : 1 < 3 := by decide
  have hab : Nat.Coprime 3 1 := by decide
  have hn : 2 ≤ 4 := by decide
  have hp : Nat.Prime 2 := Nat.prime_two
  have hpΦ : (2 : ℤ) ∣ homogenizedCyclotomic 4 (3 : ℤ) (1 : ℤ) := by
    rw [homogenizedCyclotomic_one_right,
      show (4 : ℕ) = 2 ^ (1 + 1) by decide,
      cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    norm_num [Finset.sum_range_succ]
  have hk : 0 < 1 := by decide
  have hpk : (2 : ℤ) ∣ (3 : ℤ) ^ 1 - (1 : ℤ) ^ 1 := by decide
  have hkmin : ∀ m, 0 < m → m < 1 → ¬ (2 : ℤ) ∣ (3 : ℤ) ^ m - (1 : ℤ) ^ m := by
    intro m hm0 hmk _
    omega
  have h := prime_dvd_homogenizedCyclotomic_cases (a := 3) (b := 1) (n := 4) (p := 2)
    (k := 1) hb hba hab hn hp hpΦ hk hpk hkmin
  rcases h with h1 | h2 | h3
  · exact h1
  · exfalso
    have hle := h2.1
    omega
  · exfalso
    have hlt := h3.2.2.1
    omega

theorem test_primitive : (3 ≤ 13 ∧ 3 = 3 ∧
    IntegerSequence.IsPrimitivePrimeDivisor (fun m => (3 : ℤ) ^ m - (1 : ℤ) ^ m) 3 13) := by
  have hb : 0 < 1 := by decide
  have hba : 1 < 3 := by decide
  have hab : Nat.Coprime 3 1 := by decide
  have hn : 2 ≤ 3 := by decide
  have hp : Nat.Prime 13 := by decide
  have hpΦ : (13 : ℤ) ∣ homogenizedCyclotomic 3 (3 : ℤ) (1 : ℤ) := by
    rw [homogenizedCyclotomic_one_right, cyclotomic_three]
    norm_num
  have hk : 0 < 3 := by decide
  have hpk : (13 : ℤ) ∣ (3 : ℤ) ^ 3 - (1 : ℤ) ^ 3 := by decide
  have hkmin : ∀ m, 0 < m → m < 3 → ¬ (13 : ℤ) ∣ (3 : ℤ) ^ m - (1 : ℤ) ^ m := by
    intro m hm0 hmk
    have hm : m = 1 ∨ m = 2 := by omega
    rcases hm with rfl | rfl <;> decide
  have h := prime_dvd_homogenizedCyclotomic_cases (a := 3) (b := 1) (n := 3) (p := 13)
    (k := 3) hb hba hab hn hp hpΦ hk hpk hkmin
  rcases h with h1 | h2 | h3
  · exfalso
    have heq := h1.1
    omega
  · exact h2
  · exfalso
    have hmem := h3.1
    have hdiv : ¬ (13 ∣ 3) := by decide
    have hnot : 13 ∉ Nat.primeFactors 3 := by
      simp [Nat.mem_primeFactors, hdiv]
    exact hnot hmem

theorem test_greatest : (3 ∈ Nat.primeFactors 6 ∧ (∀ r ∈ Nat.primeFactors 6, r ≤ 3) ∧
    2 < 3 ∧ (∃ β, 1 ≤ β ∧ 6 = 3 ^ β * 2) ∧
    padicValInt 3 (homogenizedCyclotomic 6 (2 : ℤ) (1 : ℤ)) = 1) := by
  have hb : 0 < 1 := by decide
  have hba : 1 < 2 := by decide
  have hab : Nat.Coprime 2 1 := by decide
  have hn : 2 ≤ 6 := by decide
  have hp : Nat.Prime 3 := by decide
  have hpΦ : (3 : ℤ) ∣ homogenizedCyclotomic 6 (2 : ℤ) (1 : ℤ) := by
    have h := congrArg (fun f : ℤ[X] => f.eval 2)
      (prod_cyclotomic_eq_X_pow_sub_one (R := ℤ) (by decide : 0 < 6))
    have hdiv : Nat.divisors 6 = {1, 2, 3, 6} := by decide
    norm_num [hdiv, eval_prod] at h
    rw [homogenizedCyclotomic_one_right]
    have hval : (cyclotomic 6 ℤ).eval 2 = 3 := by omega
    rw [hval]
  have hk : 0 < 2 := by decide
  have hpk : (3 : ℤ) ∣ (2 : ℤ) ^ 2 - (1 : ℤ) ^ 2 := by decide
  have hkmin : ∀ m, 0 < m → m < 2 → ¬ (3 : ℤ) ∣ (2 : ℤ) ^ m - (1 : ℤ) ^ m := by
    intro m hm0 hmk
    have hm1 : m = 1 := by omega
    rw [hm1]
    decide
  have h := prime_dvd_homogenizedCyclotomic_cases (a := 2) (b := 1) (n := 6) (p := 3)
    (k := 2) hb hba hab hn hp hpΦ hk hpk hkmin
  rcases h with h1 | h2 | h3
  · exfalso
    have heq := h1.1
    omega
  · exfalso
    have heq := h2.2.1
    omega
  · exact h3

end MathlibExtTest.NumberTheory.LargeZsigmondyPrimesPrimeDvdHomogenizedCyclotomicCases
