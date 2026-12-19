/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WieferichPairExcludedFromPrimeExponentMersennes
import MathlibExt.NumberTheory.WieferichPrime

open MetaMathlibExt

example : ¬3511 ∣ mersenne 13 :=
  (wieferich_pair_excluded_from_prime_exponent_mersennes.2.2.2.2.2.2 13 (by decide)).2

-- Both exclusions at the smallest prime exponent, where the Mersenne number is 3.
example : ¬1093 ∣ mersenne 2 ∧ ¬3511 ∣ mersenne 2 :=
  wieferich_pair_excluded_from_prime_exponent_mersennes.2.2.2.2.2.2 2 Nat.prime_two

-- The two exact orders modulo the primes.
example : orderOf (2 : ZMod 1093) = 364 ∧ orderOf (2 : ZMod 3511) = 1755 :=
  ⟨wieferich_pair_excluded_from_prime_exponent_mersennes.2.2.2.2.1,
    wieferich_pair_excluded_from_prime_exponent_mersennes.2.2.2.2.2.1⟩

-- The prime-and-square-congruence certificates make both primes Wieferich primes.
private lemma bridge {p : ℕ} (hp : p.Prime) (h : (2 : ZMod (p ^ 2)) ^ (p - 1) = 1) :
    p.IsWieferichPrime :=
  (Nat.isWieferichPrime_iff_modEq p).2 ⟨hp, (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; exact h)⟩

example : Nat.IsWieferichPrime 1093 ∧ Nat.IsWieferichPrime 3511 := by
  obtain ⟨p₁, p₂, c₁, c₂, -⟩ := wieferich_pair_excluded_from_prime_exponent_mersennes
  exact ⟨bridge p₁ c₁, bridge p₂ c₂⟩
