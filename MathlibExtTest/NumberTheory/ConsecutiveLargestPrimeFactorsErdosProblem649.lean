/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Basic
import MathlibExt.NumberTheory.ConsecutiveLargestPrimeFactorsErdosProblem649

open MathlibExt.NumberTheory.ConsecutiveLargestPrimeFactorsErdosProblem649Wanted

-- Exponents in the three residue classes modulo 3 never give −1 modulo 7.
example : 2 ^ 3 % 7 = 1 := by decide
example : 2 ^ 4 % 7 = 2 := by decide
example : 2 ^ 5 % 7 = 4 := by decide

-- At these powers of 2, the successors 9, 17 and 33 have largest prime factors 3, 17 and 11.
example : (8 : ℕ).primeFactors.sup id = 2 ∧ (9 : ℕ).primeFactors.sup id = 3 := by decide +kernel
example : (16 : ℕ).primeFactors.sup id = 2 ∧ (17 : ℕ).primeFactors.sup id = 17 := by decide +kernel
example : (32 : ℕ).primeFactors.sup id = 2 ∧ (33 : ℕ).primeFactors.sup id = 11 := by decide +kernel

-- The obstruction is for the ordered pair (2, 7); the reverse pair occurs at n = 7.
example : (7 : ℕ).primeFactors.sup id = 7 ∧ (8 : ℕ).primeFactors.sup id = 2 := by decide +kernel

example : ¬ consecutiveLargestPrimeFactors := consecutiveLargestPrimeFactors_refuted

-- The large-primes form: with `p = 3` and `q = 23 ≡ -1 (mod 4 · 3!)`, the primes `2` and `3` are
-- squares modulo `23`, and no `n` below `1000` with `P(n) = 3` has `23 ∣ n + 1`.
example : (5 : ZMod 23) * 5 = (2 : ℕ) ∧ (7 : ZMod 23) * 7 = (3 : ℕ) := by decide
example : ∀ n < 1000, n.primeFactors.sup id = 3 → ¬ 23 ∣ n + 1 := by decide +kernel

example (hq : Fact (Nat.Prime 23)) : IsSquare ((3 : ℕ) : ZMod 23) :=
  isSquare_natCast_prime_of_dvd 3 23 (by decide) (by decide) (by decide) 3 Nat.prime_three le_rfl

example (hq : Fact (Nat.Prime 23)) (n : ℕ) (hn : n.primeFactors.sup id = 3) : ¬ 23 ∣ n + 1 :=
  not_dvd_succ_of_forall_prime_isSquare 3 23 (by decide)
    (fun ℓ hℓ hℓ3 => isSquare_natCast_prime_of_dvd 3 23 (by decide) (by decide) (by decide) ℓ
      hℓ hℓ3) n hn

example : ¬ consecutiveLargestPrimeFactorsLargePrimes :=
  consecutiveLargestPrimeFactorsLargePrimes_refuted
