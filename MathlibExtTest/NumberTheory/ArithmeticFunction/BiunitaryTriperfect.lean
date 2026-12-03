/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryTriperfect

/-! # Tests for `MathlibExt.NumberTheory.ArithmeticFunction.BiunitaryTriperfect` -/

namespace MathlibExtTest.NumberTheory.ArithmeticFunction.BiunitaryTriperfect

open MetaMathlibExt

-- At `p = 2`, `m = 1`, `e = 3`, the first bound reads `5 / 4 ≤ σ**(8) / 8`.
example : (5 / 4 : ℚ) ≤ (sigmaBiunitary (2 ^ 3) : ℚ) / ((2 : ℕ) : ℚ) ^ 3 := by
  have hLHS : (sigmaBiunitary (2 ^ (2 * 1)) : ℚ) / ((2 : ℕ) : ℚ) ^ (2 * 1) = 5 / 4 := by
    have hexp : (2 : ℕ) ^ (2 * 1) = 4 := by decide
    have hexp2 : 2 * 1 = 2 := by decide
    rw [hexp, hexp2, sigmaBiunitary_four]
    norm_num
  rw [← hLHS]
  exact (sigmaBiunitary_prime_pow_div_ge_of_two_mul_sub_one_le 2 1 3
    (by decide) (by decide) (by decide)).1

-- At `p = 2`, `m = 1`, `e = 3`, the second bound reads `3 / 2 ≤ σ**(8) / 8`.
example : (3 / 2 : ℚ) ≤ (sigmaBiunitary (2 ^ 3) : ℚ) / ((2 : ℕ) : ℚ) ^ 3 := by
  have hsum : ∑ i ∈ Finset.range (1 + 1), 1 / ((2 : ℕ) : ℚ) ^ i = 3 / 2 := by
    norm_num [Finset.sum_range_succ]
  rw [← hsum]
  exact (sigmaBiunitary_prime_pow_div_ge_of_two_mul_sub_one_le 2 1 3
    (by decide) (by decide) (by decide)).2 (by decide)

-- At `p = 3`, `m = 2`, `e = 3`, the second bound is nearly tight: `13 / 9 ≤ 40 / 27`.
example : (13 / 9 : ℚ) ≤ (sigmaBiunitary (3 ^ 3) : ℚ) / ((3 : ℕ) : ℚ) ^ 3 := by
  have hsum : ∑ i ∈ Finset.range (2 + 1), 1 / ((3 : ℕ) : ℚ) ^ i = 13 / 9 := by
    norm_num [Finset.sum_range_succ]
  rw [← hsum]
  exact (sigmaBiunitary_prime_pow_div_ge_of_two_mul_sub_one_le 3 2 3
    (by decide) (by decide) (by decide)).2 (by decide)

-- Successive exponents give a monotone chain at `p = 2`.
example (m : ℕ) (hm : 0 < m) :
    (sigmaBiunitary (2 ^ (2 * m)) : ℚ) / ((2 : ℕ) : ℚ) ^ (2 * m) ≤
      (sigmaBiunitary (2 ^ (2 * m + 1)) : ℚ) / ((2 : ℕ) : ℚ) ^ (2 * m + 1) :=
  (sigmaBiunitary_prime_pow_div_ge_of_two_mul_sub_one_le 2 m (2 * m + 1)
    (by decide) hm (by omega)).1

-- The odd number `15 = 3 * 5` has two distinct prime factors, so `4 ∣ σ**(15)`.
example : 4 ∣ sigmaBiunitary 15 := by
  have hcard : (15 : ℕ).primeFactors.card = 2 := by
    rw [show (15 : ℕ) = 3 * 5 by rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors (by decide : Nat.Prime 3),
      Nat.Prime.primeFactors (by decide : Nat.Prime 5)]
    decide
  have h := two_pow_card_primeFactors_dvd_sigmaBiunitary_of_odd 15 ⟨7, rfl⟩
  rw [hcard] at h
  simpa using h

-- An odd number with at least two distinct prime factors has `4 ∣ σ**(n)`.
example (n : ℕ) (hn : Odd n) (hω : 2 ≤ n.primeFactors.card) : 4 ∣ sigmaBiunitary n := by
  have h := two_pow_card_primeFactors_dvd_sigmaBiunitary_of_odd n hn
  have h4 : (4 : ℕ) = 2 ^ 2 := rfl
  rw [h4]
  exact (pow_dvd_pow 2 hω).trans h

-- The biunitary divisor sum of an odd prime power is even.
example (p e : ℕ) (hp : p.Prime) (hodd : Odd p) (he : 1 ≤ e) :
    Even (sigmaBiunitary (p ^ e)) := by
  have hn : Odd (p ^ e) := hodd.pow
  have h := two_pow_card_primeFactors_dvd_sigmaBiunitary_of_odd (p ^ e) hn
  have hcard : (p ^ e).primeFactors.card = 1 := by
    rw [Nat.primeFactors_prime_pow (by omega) hp]
    simp
  rw [hcard, pow_one] at h
  exact even_iff_two_dvd.mpr h

-- The chain for `f = 3` uses the factors `5 ∣ 40`, `13 ∣ 26` and `17 ∣ 170`.
example : sigmaBiunitary (3 ^ 3) = 40 ∧ sigmaBiunitary (5 ^ 2) = 26 ∧
    sigmaBiunitary (13 ^ 2) = 170 ∧ sigmaBiunitary (17 ^ 2) = 290 := by
  rw [sigmaBiunitary_prime_pow_eq_mul_sum (p := 3) (by decide) 3 (by decide),
    sigmaBiunitary_prime_pow_eq_mul_sum (p := 5) (by decide) 2 (by decide),
    sigmaBiunitary_prime_pow_eq_mul_sum (p := 13) (by decide) 2 (by decide),
    sigmaBiunitary_prime_pow_eq_mul_sum (p := 17) (by decide) 2 (by decide)]
  norm_num [Finset.sum_range_succ]

example : (3 : ℚ) < (495 / 256) * (40 / 27) * (6 / 5) ∧
    (3 : ℚ) < (495 / 256) * (40 / 27) * (26 / 25) * (14 / 13) ∧
    (3 : ℚ) < (495 / 256) * (40 / 27) * (26 / 25) * (170 / 169) * (18 / 17) := by
  norm_num

-- The sums at `3^3`, `13^2` and `17^2` each contribute a factor of five.
example : 125 ∣ sigmaBiunitary (3 ^ 3) * sigmaBiunitary (13 ^ 2) * sigmaBiunitary (17 ^ 2) := by
  rw [sigmaBiunitary_prime_pow_eq_mul_sum (p := 3) (by decide) 3 (by decide),
    sigmaBiunitary_prime_pow_eq_mul_sum (p := 13) (by decide) 2 (by decide),
    sigmaBiunitary_prime_pow_eq_mul_sum (p := 17) (by decide) 2 (by decide)]
  norm_num [Finset.sum_range_succ]

example (N : ℕ) (hN : 0 < N) (hσ : sigmaBiunitary N = 3 * N)
    (hf : N.factorization 3 = 3) : N.factorization 2 < 7 := by
  have hf' : 3 ≤ N.factorization 3 := by omega
  exact lt_of_not_ge fun he =>
    not_seven_le_and_factorization_three_eq_three N hN hσ hf' ⟨he, hf⟩

-- A biunitary triperfect number with `3`-exponent at least `3` is divisible by `16`.
example (N : ℕ) (hN : 0 < N) (hσ : sigmaBiunitary N = 3 * N)
    (hf : 3 ≤ N.factorization 3) : 16 ∣ N := by
  have h4 := four_le_factorization_two_of_biunitaryTriperfect N hN hσ hf
  have h24 : (2 : ℕ) ^ 4 ∣ N :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hN.ne').mpr h4
  have h216 : (2 : ℕ) ^ 4 = 16 := rfl
  rw [h216] at h24
  exact h24

-- The witnesses used at the three small exponents are primes outside the excluded set.
example : ∀ p ∈ ({5, 7, 17, 157} : Finset ℕ),
    p.Prime ∧ p ∉ ({2, 3, 41, 547} : Finset ℕ) := by decide

-- Direct witnesses at the three small exponents.
example : 5 ∣ sigmaBiunitary (13 ^ 2) ∧ 17 ∣ sigmaBiunitary (13 ^ 2) := by
  rw [sigmaBiunitary_prime_pow_eq_mul_sum (p := 13) (by decide) 2 (by decide)]
  norm_num [Finset.sum_range_succ]

example : 5 ∣ sigmaBiunitary (13 ^ 3) ∧ 7 ∣ sigmaBiunitary (13 ^ 3) := by
  rw [sigmaBiunitary_prime_pow_eq_mul_sum (p := 13) (by decide) 3 (by decide)]
  norm_num [Finset.sum_range_succ]

example : 7 ∣ sigmaBiunitary (13 ^ 4) ∧ 157 ∣ sigmaBiunitary (13 ^ 4) := by
  rw [sigmaBiunitary_prime_pow_eq_mul_sum (p := 13) (by decide) 4 (by decide)]
  norm_num [Finset.sum_range_succ]

-- The geometric block has length three (a multiple of three), four (even), or five (odd).
example : (157 : ℕ) ≠ 61 ∧ Nat.Prime 157 ∧ Nat.Prime 61 ∧
    157 ∣ sigmaBiunitary (13 ^ 5) ∧ 61 ∣ sigmaBiunitary (13 ^ 5) ∧
    157 ∉ ({2, 3, 41, 547} : Finset ℕ) ∧ 61 ∉ ({2, 3, 41, 547} : Finset ℕ) := by
  rw [sigmaBiunitary_prime_pow_eq_mul_sum (p := 13) (by decide) 5 (by decide)]
  refine ⟨by decide, by decide, by decide, ?_, ?_, by decide, by decide⟩ <;>
    norm_num [Finset.sum_range_succ]

example : (14281 : ℕ) ≠ 5 ∧ Nat.Prime 14281 ∧ Nat.Prime 5 ∧
    14281 ∣ sigmaBiunitary (13 ^ 7) ∧ 5 ∣ sigmaBiunitary (13 ^ 7) ∧
    14281 ∉ ({2, 3, 41, 547} : Finset ℕ) ∧ 5 ∉ ({2, 3, 41, 547} : Finset ℕ) := by
  rw [sigmaBiunitary_prime_pow_eq_mul_sum (p := 13) (by decide) 7 (by decide)]
  refine ⟨by decide, by norm_num, by decide, ?_, ?_, by decide, by decide⟩ <;>
    norm_num [Finset.sum_range_succ]

example : (11 : ℕ) ≠ 30941 ∧ Nat.Prime 11 ∧ Nat.Prime 30941 ∧
    11 ∣ sigmaBiunitary (13 ^ 9) ∧ 30941 ∣ sigmaBiunitary (13 ^ 9) ∧
    11 ∉ ({2, 3, 41, 547} : Finset ℕ) ∧ 30941 ∉ ({2, 3, 41, 547} : Finset ℕ) := by
  rw [sigmaBiunitary_prime_pow_eq_mul_sum (p := 13) (by decide) 9 (by decide)]
  refine ⟨by decide, by decide, by norm_num, ?_, ?_, by decide, by decide⟩ <;>
    norm_num [Finset.sum_range_succ]

-- Order certificates for the excluded primes and replacement prime divisibilities.
example : (13 : ℕ) ^ 40 % 41 = 1 ∧ 13 ^ 20 % 41 = 40 ∧ 13 ^ 8 % 41 = 10 ∧
    (13 : ℕ) ^ 40 % 14281 = 1 ∧ 13 ^ 20 % 14281 = 14280 := by
  norm_num

example : (13 : ℕ) ^ 21 % 547 = 1 ∧ 13 ^ 7 % 547 = 506 ∧ 13 ^ 3 % 547 = 9 ∧
    (13 : ℕ) ^ 3 % 61 = 1 := by
  norm_num

example (g : ℕ) (hg : 2 ≤ g) : 2 ≤ (sigmaBiunitary (13 ^ g)).primeFactors.card := by
  obtain ⟨p, q, hpq, hp, hq, hpd, hqd, -, -⟩ :=
    exists_two_primes_dvd_sigmaBiunitary_thirteen_pow g hg
  have hσ : sigmaBiunitary (13 ^ g) ≠ 0 := by
    rw [sigmaBiunitary_prime_pow_eq_mul_sum (p := 13) (by decide) g (by omega)]
    have hr : 0 ∈ Finset.range ((g + 1) / 2) := Finset.mem_range.mpr (by omega)
    have hpos : 0 < ∑ i ∈ Finset.range ((g + 1) / 2), (13 : ℕ) ^ i :=
      lt_of_lt_of_le (by decide : 0 < (13 : ℕ) ^ 0)
        (Finset.single_le_sum (fun i _ => Nat.zero_le ((13 : ℕ) ^ i)) hr)
    exact (mul_pos (Nat.succ_pos _) hpos).ne'
  have hsubset : ({p, q} : Finset ℕ) ⊆ (sigmaBiunitary (13 ^ g)).primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpd, hσ⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq, hqd, hσ⟩
  simpa [hpq] using Finset.card_le_card hsubset

-- The same conclusion from the divisibility hypothesis `27 ∣ N`.
example (N : ℕ) (hN : 0 < N) (hσ : sigmaBiunitary N = 3 * N) (h27 : 27 ∣ N) :
    16 ∣ N := by
  have hf : 3 ≤ N.factorization 3 := by
    have h33 : (3 : ℕ) ^ 3 ∣ N := by
      have h273 : (27 : ℕ) = 3 ^ 3 := rfl
      rw [h273] at h27
      exact h27
    exact (Nat.prime_three.pow_dvd_iff_le_factorization hN.ne').mp h33
  have h4 := four_le_factorization_two_of_biunitaryTriperfect N hN hσ hf
  have h24 : (2 : ℕ) ^ 4 ∣ N :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hN.ne').mpr h4
  have h216 : (2 : ℕ) ^ 4 = 16 := rfl
  rw [h216] at h24
  exact h24

-- For `f = 4`, the forced chain starts at `7 ∣ 112`, then `25 ∣ 50` and `13 ∣ 26`.
example : sigmaBiunitary (3 ^ 4) = 112 ∧ sigmaBiunitary (7 ^ 2) = 50 ∧
    sigmaBiunitary (5 ^ 2) = 26 ∧ sigmaBiunitary (13 ^ 2) = 170 := by
  rw [sigmaBiunitary_prime_pow_eq_mul_sum (p := 3) (by decide) 4 (by decide),
    sigmaBiunitary_prime_pow_eq_mul_sum (p := 7) (by decide) 2 (by decide),
    sigmaBiunitary_prime_pow_eq_mul_sum (p := 5) (by decide) 2 (by decide),
    sigmaBiunitary_prime_pow_eq_mul_sum (p := 13) (by decide) 2 (by decide)]
  norm_num [Finset.sum_range_succ]

-- If a forced prime does not occur squared, the respective product exceeds `3`.
example : (3 : ℚ) < (495 / 256) * (112 / 81) * (8 / 7) ∧
    (3 : ℚ) < (495 / 256) * (112 / 81) * (50 / 49) * (6 / 5) ∧
    (3 : ℚ) < (495 / 256) * (112 / 81) * (50 / 49) * (26 / 25) * (14 / 13) := by
  norm_num

-- If all three forced primes occur squared, their sums force a third factor of five.
example : 125 ∣ sigmaBiunitary (7 ^ 2) * sigmaBiunitary (13 ^ 2) := by
  rw [sigmaBiunitary_prime_pow_eq_mul_sum (p := 7) (by decide) 2 (by decide),
    sigmaBiunitary_prime_pow_eq_mul_sum (p := 13) (by decide) 2 (by decide)]
  norm_num [Finset.sum_range_succ]

example (N : ℕ) (hN : 0 < N) (hσ : sigmaBiunitary N = 3 * N)
    (hf : N.factorization 3 = 4) : N.factorization 2 < 7 := by
  have hf' : 3 ≤ N.factorization 3 := by omega
  exact lt_of_not_ge fun he =>
    not_seven_le_and_factorization_three_eq_four N hN hσ hf' ⟨he, hf⟩

-- Case (A): σ**(3^5) = 28 · 13, and 13 meets the upper bound exactly.
example : 13 ∣ sigmaBiunitary (3 ^ 5) ∧ Nat.Prime 13 ∧ 5 < 13 ∧ 13 ≤ (3 ^ 3 - 1) / 2 := by
  rw [sigmaBiunitary_three_pow_eq_mul 5 3 0 (by decide) (by decide) (by decide)]
  decide

-- Case (B): 3280 and 9760 are the sums at `f = 7, 8`; at `f = 10` the sum is 88330.
example : sigmaBiunitary (3 ^ 7) = 3280 ∧ 5 ∣ sigmaBiunitary (3 ^ 7) ∧
    sigmaBiunitary (3 ^ 8) = 9760 ∧ 5 ∣ sigmaBiunitary (3 ^ 8) ∧
    5 ∣ sigmaBiunitary (3 ^ 10) ∧ 10 % 4 = 2 := by
  rw [sigmaBiunitary_three_pow_eq_mul 7 4 0 (by decide) (by decide) (by decide),
    sigmaBiunitary_three_pow_eq_mul 8 5 1 (by decide) (by decide) (by decide),
    sigmaBiunitary_three_pow_eq_mul 10 6 1 (by decide) (by decide) (by decide)]
  decide

-- Case (C): at `f = 12`, the factor 364 contains 13; at `f = 16`, 7 divides 19684.
example : 13 ∣ sigmaBiunitary (3 ^ 12) ∧ Nat.Prime 13 ∧ 5 < 13 ∧ 13 ^ 2 ≤ (3 ^ 6 - 1) / 2 := by
  rw [sigmaBiunitary_three_pow_eq_mul 12 7 1 (by decide) (by decide) (by decide)]
  decide

example : 7 ∣ sigmaBiunitary (3 ^ 16) ∧ Nat.Prime 7 ∧ 5 < 7 ∧ 7 ^ 2 ≤ (3 ^ 8 - 1) / 2 := by
  rw [sigmaBiunitary_three_pow_eq_mul 16 9 1 (by decide) (by decide) (by decide)]
  norm_num

-- The composite geometric factor 88573 = 23 · 3851 also gives case (C) at `t = 12`.
example : 23 ∣ sigmaBiunitary (3 ^ 22) ∧ Nat.Prime 23 ∧ 5 < 23 ∧ 23 ^ 2 ≤ (3 ^ 11 - 1) / 2 := by
  rw [sigmaBiunitary_three_pow_eq_mul 22 12 1 (by decide) (by decide) (by decide)]
  norm_num

-- Case (D): at `f = 6`, the geometric factor is the prime 13 and `t = 4`.
example : 4 ∣ 4 ∧ ((3 ^ (4 - 1) - 1) / 2 : ℕ).Prime ∧ 13 ∣ sigmaBiunitary (3 ^ 6) := by
  rw [sigmaBiunitary_three_pow_eq_mul 6 4 1 (by decide) (by decide) (by decide)]
  decide

-- A client can discard cases (A) and (B) for this even exponent and odd `t`.
example : ∃ p, p.Prime ∧ p ∣ sigmaBiunitary (3 ^ 12) ∧ 5 < p ∧ p ^ 2 ≤ (3 ^ 6 - 1) / 2 := by
  rcases sigmaBiunitary_three_pow_cases 12 7 1 (by decide) (by decide) (by decide) with
    h | h | h | h
  · exact (by decide : ¬ (1 : ℕ) = 0).elim h.1
  · exact (by decide : ¬ (12 % 4 = 2 ∨ (12 : ℕ) = 7 ∨ 12 = 8)).elim h.2
  · exact h
  · exact (by decide : ¬ (4 : ℕ) ∣ 7).elim h.1

-- The sum at `2^5` forces a factor of seven; the sum at `7^2` forces two factors of five.
example : sigmaBiunitary (2 ^ 5) = 63 ∧ sigmaBiunitary (7 ^ 2) = 50 ∧
    sigmaBiunitary (3 ^ 6) = 1066 := by
  rw [sigmaBiunitary_prime_pow_eq_mul_sum (p := 2) (by decide) 5 (by decide),
    sigmaBiunitary_prime_pow_eq_mul_sum (p := 7) (by decide) 2 (by decide),
    sigmaBiunitary_prime_pow_eq_mul_sum (p := 3) (by decide) 6 (by decide)]
  norm_num [Finset.sum_range_succ]

-- These products exclude exponent other than two at seven, and then `f ≠ 4`.
example : (3 : ℚ) < (63 / 32) * (112 / 81) * (8 / 7) ∧
    (3 : ℚ) < (63 / 32) * (1066 / 729) * (50 / 49) * (26 / 25) := by
  norm_num

-- At `f = 4`, there are six factors of two in the product already at exponent two at five.
example : 64 ∣ sigmaBiunitary (3 ^ 4) * sigmaBiunitary (7 ^ 2) * sigmaBiunitary (5 ^ 2) ∧
    ¬ (64 : ℕ) ∣ 3 * (2 ^ 5 * 3 ^ 4 * 7 ^ 2 * 5 ^ 2) := by
  rw [sigmaBiunitary_prime_pow_eq_mul_sum (p := 3) (by decide) 4 (by decide),
    sigmaBiunitary_prime_pow_eq_mul_sum (p := 7) (by decide) 2 (by decide),
    sigmaBiunitary_prime_pow_eq_mul_sum (p := 5) (by decide) 2 (by decide)]
  norm_num [Finset.sum_range_succ]

example (N : ℕ) (hN : 0 < N) (he : N.factorization 2 = 5)
    (hf : 3 ≤ N.factorization 3) : sigmaBiunitary N ≠ 3 * N :=
  fun hσ => factorization_two_ne_five_of_biunitaryTriperfect N hN hσ hf he

end MathlibExtTest.NumberTheory.ArithmeticFunction.BiunitaryTriperfect
