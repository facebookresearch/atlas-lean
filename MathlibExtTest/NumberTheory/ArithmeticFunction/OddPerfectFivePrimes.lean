/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectFivePrimes
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum.Prime

/-! # Sylvester's bound rules out odd numbers supported on four given primes -/

-- In particular, this covers 1155 and every choice of exponents on its four primes.
example (a b c d : ℕ) : ¬ (3 ^ a * 5 ^ b * 7 ^ c * 11 ^ d : ℕ).Perfect := by
  let N : ℕ := 3 ^ a * 5 ^ b * 7 ^ c * 11 ^ d
  have hodd : Odd N := by
    apply Odd.mul (Odd.mul (Odd.mul (Odd.pow (show Odd (3 : ℕ) from ⟨1, rfl⟩))
      (Odd.pow (show Odd (5 : ℕ) from ⟨2, rfl⟩))) (Odd.pow (show Odd (7 : ℕ) from ⟨3, rfl⟩)))
    exact Odd.pow (show Odd (11 : ℕ) from ⟨5, rfl⟩)
  have hsub : N.primeFactors ⊆ ({3, 5, 7, 11} : Finset ℕ) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd : p ∣ (3 ^ a * 5 ^ b * 7 ^ c * 11 ^ d : ℕ) := Nat.dvd_of_mem_primeFactors hp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hpr.dvd_mul.mp hd with h | h
    · rcases hpr.dvd_mul.mp h with h | h
      · rcases hpr.dvd_mul.mp h with h | h
        · exact Or.inl (Nat.prime_eq_prime_of_dvd_pow hpr (by norm_num : Nat.Prime 3) h)
        · exact Or.inr (Or.inl (Nat.prime_eq_prime_of_dvd_pow hpr (by norm_num : Nat.Prime 5) h))
      · exact Or.inr (Or.inr (Or.inl
          (Nat.prime_eq_prime_of_dvd_pow hpr (by norm_num : Nat.Prime 7) h)))
    · exact Or.inr (Or.inr (Or.inr
        (Nat.prime_eq_prime_of_dvd_pow hpr (by norm_num : Nat.Prime 11) h)))
  intro hperf
  have hbound := MetaMathlibExt.oddPerfect_five_le_card_primeFactors
    (N := N) (hodd := hodd) (hperf := hperf)
  have hcard := Finset.card_le_card hsub
  have hfour : ({3, 5, 7, 11} : Finset ℕ).card = 4 := by decide
  omega
