/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.ErdosProblem699.Statement
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

open OpenConjectures.NumberTheory.ErdosProblem699

example : Nat.gcd (Nat.choose 28 5) (Nat.choose 28 14) = 1080 := by decide
example : 5 ∣ Nat.gcd (Nat.choose 28 5) (Nat.choose 28 14) := by decide
example : ∀ p : ℕ, p.Prime → p ∣ 1080 → p ≤ 5 := by
  intro p hp hd
  rw [show 1080 = 2 ^ 3 * 3 ^ 3 * 5 from by decide] at hd
  rcases hp.dvd_mul.mp hd with h23 | h5
  · rcases hp.dvd_mul.mp h23 with h2 | h3
    · have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow h2)
      subst p
      decide
    · have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
        (hp.dvd_of_dvd_pow h3)
      subst p
      decide
  · have heq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5
    subst p
    decide
example (h : binomial_pair_common_large_prime_divisor) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ Nat.gcd (Nat.choose 28 5) (Nat.choose 28 14) :=
  h 28 5 14 (by decide) (by decide) (by decide)
example (h : binomial_pair_common_large_prime_divisor) :
    ∃ p : ℕ, p.Prime ∧ 1 ≤ p ∧ p ∣ Nat.gcd (Nat.choose 5 1) (Nat.choose 5 2) :=
  h 5 1 2 (by decide) (by decide) (by decide)
