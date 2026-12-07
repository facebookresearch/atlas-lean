/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Defs
public import MathlibExt.NumberTheory.ArithmeticFunction.PrimitiveNondeficient
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.PrimitiveNondeficient
import MathlibExt.NumberTheory.PrimitiveNondeficientGrun
import MathlibExt.NumberTheory.PrimitiveNondeficientPuchta

/-!
# Small component for odd primitive non-deficient numbers with three or four prime factors

This file proves that an odd primitive non-deficient number with exactly three or exactly
four distinct prime factors has a prime factor p, with exponent a in n, such that p^(a+1)
is less than twice the radical of n.

Statements from Joshua Zelinsky, "Must a Primitive Non-Deficient
Number Always Have a Small Component?", *Journal of Integer
Sequences* 29 (2026), Article 26.4.3
(<https://cs.uwaterloo.ca/journals/JIS/VOL29/Zelinsky/zel14.tex>).
-/

set_option autoImplicit false

namespace MathlibExt.NumberTheory.PrimitiveNondeficientWanted

/-- Every prime factor of an odd number is at least three. -/
private theorem three_le_of_mem_primeFactors (n q : ℕ) (hno : Odd n)
    (hq : q ∈ n.primeFactors) : 3 ≤ q := by
  have hprime : q.Prime := (Nat.mem_primeFactors.mp hq).1
  obtain ⟨m, hm⟩ := hno.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  have h2 := hprime.two_le
  omega

/-- The radical exceeds twice the phi-product for a non-deficient number. -/
private theorem radical_gt_two_mul_phi (n : ℕ) (hn : IsNondeficient n)
    (hne : n.primeFactors.Nonempty) :
    2 * ∏ p ∈ n.primeFactors, (p - 1) < ∏ q ∈ n.primeFactors, q := by
  obtain ⟨p₁, hp₁⟩ := hne
  have hH2 : 2 < abundancySup n := by
    have hnpos : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn.1
    have hindex : 2 ≤ abundancyIndex n := by
      rw [abundancyIndex, le_div_iff₀ hnpos]
      exact_mod_cast hn.2
    apply hindex.trans_lt
    have hprod : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
      have h : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Nat.prod_primeFactors_pow_factorization hn.1
      simpa only [Nat.cast_prod, Nat.cast_pow] using congrArg (fun m : ℕ => (m : ℚ)) h
    rw [abundancyIndex, Nat.sum_divisors hn.1, hprod]
    simp only [Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Finset.prod_div_distrib, abundancySup]
    refine Finset.prod_lt_prod_of_nonempty₀ ?_ ?_ ⟨p₁, hp₁⟩
    · intro p hp
      have hp0 : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      apply div_pos _ (pow_pos hp0 _)
      exact Finset.sum_pos (fun i _ => pow_pos hp0 i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    · intro p hp
      have hp1 : (1 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      rw [div_lt_div_iff₀ (pow_pos (zero_lt_one.trans hp1) _) (sub_pos.mpr hp1),
        geom_sum_mul, pow_succ']
      exact sub_lt_self _ zero_lt_one
  have hdiv : abundancySup n = ((∏ q ∈ n.primeFactors, q : ℕ) : ℚ)
      / ((∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℚ) := by
    have hcast : ∀ p ∈ n.primeFactors, ((p : ℚ) - 1) = (((p - 1 : ℕ)) : ℚ) := by
      intro p hp
      have hpp := (Nat.mem_primeFactors.mp hp).1
      rw [Nat.cast_sub hpp.one_le]
      simp
    simp only [abundancySup, Finset.prod_div_distrib]
    congr 1
    · exact (Nat.cast_prod _ _).symm
    · rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro p hp
      exact hcast p hp
  rw [hdiv] at hH2
  have hphi : (0 : ℚ) < ((∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℚ) := by
    have hpos : 0 < ∏ p ∈ n.primeFactors, (p - 1) := by
      apply Finset.prod_pos
      intro p hp
      have h2 := (Nat.mem_primeFactors.mp hp).1.two_le
      omega
    exact_mod_cast hpos
  have hlt : (2 : ℚ) * ((∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℚ)
      < ((∏ q ∈ n.primeFactors, q : ℕ) : ℚ) :=
    (lt_div_iff₀ hphi).mp hH2
  exact_mod_cast hlt

/-- A prime ratio over a prime is positive. -/
private theorem prime_ratio_pos {q : ℕ} (hq : 2 ≤ q) :
    0 < (q : ℚ) / ((q : ℚ) - 1) := by
  have h1 : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 1 < q)
  exact div_pos (by linarith) (sub_pos.mpr h1)

/-- For an odd primitive non-deficient `n` with three or four prime factors, Grün's bound
forces the least prime to be three. -/
private theorem mem_three_of_card_three_or_four (n : ℕ) (hno : Odd n)
    (hn : IsPrimitiveNondeficient n)
    (hk : n.primeFactors.card = 3 ∨ n.primeFactors.card = 4) :
    3 ∈ n.primeFactors ∧ ∀ q ∈ n.primeFactors, 3 ≤ q := by
  have hcard : 1 ≤ n.primeFactors.card := by rcases hk with h | h <;> omega
  have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₁, hp₁, hmin⟩ : ∃ p₁, p₁ ∈ n.primeFactors ∧ ∀ q ∈ n.primeFactors, p₁ ≤ q :=
    ⟨_, Finset.min'_mem _ hne, fun q hq => Finset.min'_le _ _ hq⟩
  obtain ⟨hgrun, -⟩ := grun_bounds_of_isNondeficient n p₁ hn.1 hp₁ hmin
  have h3le : 3 ≤ p₁ := three_le_of_mem_primeFactors n p₁ hno hp₁
  have hcardQ : (n.primeFactors.card : ℚ) ≤ 4 := by
    rcases hk with h | h <;> rw [h] <;> norm_num
  have hplt : (p₁ : ℚ) < 4 := by
    have h := lt_of_lt_of_le hgrun hcardQ
    linarith
  have h1 : p₁ < 4 := by exact_mod_cast hplt
  have hodd := hno.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp₁)
  have hp1eq : p₁ = 3 := by
    obtain ⟨m, hm⟩ := hodd
    omega
  subst hp1eq
  exact ⟨hp₁, hmin⟩

/-- Splitting off the prime three from the supremum bound. -/
private theorem abundancySup_eq_three_mul (n : ℕ) (h3 : 3 ∈ n.primeFactors) :
    abundancySup n
      = 3 / 2 * ∏ p ∈ n.primeFactors.erase 3, (p : ℚ) / ((p : ℚ) - 1) := by
  simp only [abundancySup]
  rw [← Finset.mul_prod_erase _ (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) h3]
  norm_num

/-- For odd `n`, every prime factor other than three is at least five. -/
private theorem five_le_of_mem_erase_three (n q : ℕ) (hno : Odd n)
    (hqS : q ∈ n.primeFactors) (hq3 : q ≠ 3) : 5 ≤ q := by
  have h3le : 3 ≤ q := three_le_of_mem_primeFactors n q hno hqS
  obtain ⟨m, hm⟩ := hno.of_dvd_nat (Nat.dvd_of_mem_primeFactors hqS)
  omega

/-- An odd primitive non-deficient number with three prime factors has prime set
{3, 5, 7}, {3, 5, 11} or {3, 5, 13}. -/
private theorem card_three_primeFactors (n : ℕ) (hno : Odd n)
    (hn : IsPrimitiveNondeficient n) (hk : n.primeFactors.card = 3) :
    n.primeFactors = {3, 5, 7} ∨ n.primeFactors = {3, 5, 11}
      ∨ n.primeFactors = {3, 5, 13} := by
  obtain ⟨h3mem, -⟩ := mem_three_of_card_three_or_four n hno hn (Or.inl hk)
  have hTcard : (n.primeFactors.erase 3).card = 2 := by
    rw [Finset.card_erase_of_mem h3mem, hk]
  obtain ⟨q₁, q₂, hlt, hT⟩ : ∃ a b : ℕ, a < b ∧ n.primeFactors.erase 3 = {a, b} := by
    obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.mp hTcard
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, h⟩
    · exact ⟨b, a, hgt, h.trans (Finset.pair_comm _ _)⟩
  have hq1S : q₁ ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (hT.symm ▸ Finset.mem_insert_self q₁ {q₂})
  have hq2S : q₂ ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (hT.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂))
  have hq1ne : q₁ ≠ 3 := Finset.ne_of_mem_erase
    (hT.symm ▸ Finset.mem_insert_self q₁ {q₂})
  have hq2ne : q₂ ≠ 3 := Finset.ne_of_mem_erase
    (hT.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂))
  have hq1ge : 5 ≤ q₁ := five_le_of_mem_erase_three n q₁ hno hq1S hq1ne
  have hq1odd := hno.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq1S)
  have hq1prime : q₁.Prime := Nat.prime_of_mem_primeFactors hq1S
  have hq2ge : 5 ≤ q₂ := five_le_of_mem_erase_three n q₂ hno hq2S hq2ne
  have hq2odd := hno.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq2S)
  have hq2prime : q₂.Prime := Nat.prime_of_mem_primeFactors hq2S
  have hH := abundancySup_eq_three_mul n h3mem
  rw [hT, Finset.prod_pair hlt.ne] at hH
  have hH2 : 2 < abundancySup n := by
    have hnpos : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn.1.1
    have hindex : 2 ≤ abundancyIndex n := by
      rw [abundancyIndex, le_div_iff₀ hnpos]
      exact_mod_cast hn.1.2
    apply hindex.trans_lt
    have hprod : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
      have h : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Nat.prod_primeFactors_pow_factorization hn.1.1
      simpa only [Nat.cast_prod, Nat.cast_pow] using congrArg (fun m : ℕ => (m : ℚ)) h
    rw [abundancyIndex, Nat.sum_divisors hn.1.1, hprod]
    simp only [Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Finset.prod_div_distrib, abundancySup]
    refine Finset.prod_lt_prod_of_nonempty₀ ?_ ?_ ⟨3, h3mem⟩
    · intro p hp
      have hp0 : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      apply div_pos _ (pow_pos hp0 _)
      exact Finset.sum_pos (fun i _ => pow_pos hp0 i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    · intro p hp
      have hp1 : (1 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      rw [div_lt_div_iff₀ (pow_pos (zero_lt_one.trans hp1) _) (sub_pos.mpr hp1),
        geom_sum_mul, pow_succ']
      exact sub_lt_self _ zero_lt_one
  have hprod : (4 : ℚ) / 3
      < (q₁ : ℚ) / ((q₁ : ℚ) - 1) * ((q₂ : ℚ) / ((q₂ : ℚ) - 1)) := by
    rw [hH] at hH2
    linarith
  have hf1pos : 0 < (q₁ : ℚ) / ((q₁ : ℚ) - 1) := prime_ratio_pos (by omega)
  have hmono : (q₂ : ℚ) / ((q₂ : ℚ) - 1) ≤ (q₁ : ℚ) / ((q₁ : ℚ) - 1) := by
    have h1 : (1 : ℚ) < (q₁ : ℚ) := by exact_mod_cast (by omega : 1 < q₁)
    have hsr : (q₁ : ℚ) ≤ (q₂ : ℚ) := by exact_mod_cast hlt.le
    rw [div_le_div_iff₀ (sub_pos.mpr (h1.trans_le hsr)) (sub_pos.mpr h1)]
    linarith
  have hsq : (4 : ℚ) / 3 < ((q₁ : ℚ) / ((q₁ : ℚ) - 1)) ^ 2 := by
    have hle : (q₁ : ℚ) / ((q₁ : ℚ) - 1) * ((q₂ : ℚ) / ((q₂ : ℚ) - 1))
        ≤ ((q₁ : ℚ) / ((q₁ : ℚ) - 1)) ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hmono hf1pos.le
    exact lt_of_lt_of_le hprod hle
  have hq1lt11 : q₁ < 11 := by
    by_contra hcon
    have hge : 11 ≤ q₁ := Nat.le_of_not_lt hcon
    have hle : (q₁ : ℚ) / ((q₁ : ℚ) - 1) ≤ 11 / 10 := by
      have hs : (1 : ℚ) < 11 := by norm_num
      have hsr : (11 : ℚ) ≤ (q₁ : ℚ) := by exact_mod_cast hge
      have h : (q₁ : ℚ) / ((q₁ : ℚ) - 1) ≤ (11 : ℚ) / ((11 : ℚ) - 1) := by
        rw [div_le_div_iff₀ (sub_pos.mpr (hs.trans_le hsr)) (sub_pos.mpr hs)]
        linarith
      simpa only [show (11 : ℚ) - 1 = 10 by norm_num] using h
    have hsq2 : ((q₁ : ℚ) / ((q₁ : ℚ) - 1)) ^ 2 ≤ (11 / 10 : ℚ) ^ 2 :=
      pow_le_pow_left₀ hf1pos.le hle 2
    norm_num at hsq2
    linarith [hsq, hsq2]
  have hq1eq : q₁ = 5 ∨ q₁ = 7 := by
    interval_cases q₁
    · exact Or.inl rfl
    · exact absurd hq1odd (by decide)
    · exact Or.inr rfl
    · exact absurd hq1odd (by decide)
    · exact absurd hq1prime (by decide)
    · exact absurd hq1odd (by decide)
  rcases hq1eq with rfl | rfl
  · have hH5 : abundancySup n
        = 3 / 2 * (5 / 4 * ((q₂ : ℚ) / ((q₂ : ℚ) - 1))) := by
      rw [hH]
      norm_num
    have hq2gt : (16 : ℚ) / 15 < (q₂ : ℚ) / ((q₂ : ℚ) - 1) := by
      rw [hH5] at hH2
      linarith
    have hq2pos : (0 : ℚ) < (q₂ : ℚ) - 1 := by
      have h1 : (1 : ℚ) < (q₂ : ℚ) := by exact_mod_cast (by omega : 1 < q₂)
      linarith
    have hq2lt16 : q₂ < 16 := by
      have h := (div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 15) hq2pos).mp hq2gt
      have h16 : (q₂ : ℚ) < 16 := by linarith
      exact_mod_cast h16
    have hq2mem : q₂ = 7 ∨ q₂ = 11 ∨ q₂ = 13 := by
      interval_cases q₂
      · exact absurd hq2odd (by decide)
      · exact Or.inl rfl
      · exact absurd hq2odd (by decide)
      · exact absurd hq2prime (by decide)
      · exact absurd hq2odd (by decide)
      · exact Or.inr (Or.inl rfl)
      · exact absurd hq2odd (by decide)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hq2odd (by decide)
      · exact absurd hq2prime (by decide)
    have hSeq : ∀ r : ℕ, n.primeFactors.erase 3 = {5, r} →
        n.primeFactors = {3, 5, r} := by
      intro r hr
      rw [← Finset.insert_erase h3mem, hr]
    rcases hq2mem with rfl | rfl | rfl
    · exact Or.inl (hSeq 7 hT)
    · exact Or.inr (Or.inl (hSeq 11 hT))
    · exact Or.inr (Or.inr (hSeq 13 hT))
  · have hH7 : abundancySup n
        = 3 / 2 * (7 / 6 * ((q₂ : ℚ) / ((q₂ : ℚ) - 1))) := by
      rw [hH]
      norm_num
    have hq2gt : (8 : ℚ) / 7 < (q₂ : ℚ) / ((q₂ : ℚ) - 1) := by
      rw [hH7] at hH2
      linarith
    have hq2pos : (0 : ℚ) < (q₂ : ℚ) - 1 := by
      have h1 : (1 : ℚ) < (q₂ : ℚ) := by exact_mod_cast (by omega : 1 < q₂)
      linarith
    have h := (div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 7) hq2pos).mp hq2gt
    have h8 : (q₂ : ℚ) < 8 := by linarith
    have hq2lt8 : q₂ < 8 := by exact_mod_cast h8
    omega

/-- Divisor sum of 945. -/
private theorem sum_divisors_945 : ∑ d ∈ Nat.divisors 945, d = 1920 := by
  have h945 : (945 : ℕ) = 27 * 35 := by norm_num
  have hcop : Nat.Coprime 27 35 := by decide
  have h27 : (27 : ℕ) = 3 ^ 3 := by norm_num
  have h35 : (35 : ℕ) = 5 * 7 := by norm_num
  have hcop57 : Nat.Coprime 5 7 := by decide
  rw [h945, hcop.sum_divisors_mul, h27, h35, hcop57.sum_divisors_mul,
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3),
    (by decide : Nat.Prime 5).sum_divisors, (by decide : Nat.Prime 7).sum_divisors]
  decide

/-- Divisor sum of 7425. -/
private theorem sum_divisors_7425 : ∑ d ∈ Nat.divisors 7425, d = 14880 := by
  have h1 : (7425 : ℕ) = 27 * 275 := by norm_num
  have hc1 : Nat.Coprime 27 275 := by decide
  have h27 : (27 : ℕ) = 3 ^ 3 := by norm_num
  have h2 : (275 : ℕ) = 25 * 11 := by norm_num
  have hc2 : Nat.Coprime 25 11 := by decide
  have h25 : (25 : ℕ) = 5 ^ 2 := by norm_num
  rw [h1, hc1.sum_divisors_mul, h27, h2, hc2.sum_divisors_mul, h25,
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5),
    (by decide : Nat.Prime 11).sum_divisors]
  decide

/-- Divisor sum of 78975. -/
private theorem sum_divisors_78975 : ∑ d ∈ Nat.divisors 78975, d = 157976 := by
  have h1 : (78975 : ℕ) = 243 * 325 := by norm_num
  have hc1 : Nat.Coprime 243 325 := by decide
  have h243 : (243 : ℕ) = 3 ^ 5 := by norm_num
  have h2 : (325 : ℕ) = 25 * 13 := by norm_num
  have hc2 : Nat.Coprime 25 13 := by decide
  have h25 : (25 : ℕ) = 5 ^ 2 := by norm_num
  rw [h1, hc1.sum_divisors_mul, h243, h2, hc2.sum_divisors_mul, h25,
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5),
    (by decide : Nat.Prime 13).sum_divisors]
  decide

/-- The case of prime factors {3, 5, 7}. -/
private theorem case_primeFactors_357 (n : ℕ) (hn : IsPrimitiveNondeficient n)
    (hS : n.primeFactors = {3, 5, 7}) :
    ∃ p ∈ n.primeFactors,
      p ^ (n.factorization p + 1) < 2 * ∏ q ∈ n.primeFactors, q := by
  have hn0 : n ≠ 0 := hn.1.1
  have hR : ∏ q ∈ n.primeFactors, q = 105 := by rw [hS]; decide
  rw [hR, hS]
  by_contra hcon
  push Not at hcon
  have h3 := hcon 3 (by decide)
  have h5 := hcon 5 (by decide)
  have h7 := hcon 7 (by decide)
  have ha1 : 4 ≤ n.factorization 3 := by
    by_contra hlt
    have hle : n.factorization 3 + 1 ≤ 4 := by omega
    have hpow : 3 ^ (n.factorization 3 + 1) ≤ 3 ^ 4 :=
      pow_le_pow_right₀ (by norm_num) hle
    norm_num at hpow
    omega
  have ha2 : 3 ≤ n.factorization 5 := by
    by_contra hlt
    have hle : n.factorization 5 + 1 ≤ 3 := by omega
    have hpow : 5 ^ (n.factorization 5 + 1) ≤ 5 ^ 3 :=
      pow_le_pow_right₀ (by norm_num) hle
    norm_num at hpow
    omega
  have ha3 : 2 ≤ n.factorization 7 := by
    by_contra hlt
    have hle : n.factorization 7 + 1 ≤ 2 := by omega
    have hpow : 7 ^ (n.factorization 7 + 1) ≤ 7 ^ 2 :=
      pow_le_pow_right₀ (by norm_num) hle
    norm_num at hpow
    omega
  have hnfactor : n
      = 3 ^ n.factorization 3 * (5 ^ n.factorization 5 * 7 ^ n.factorization 7) := by
    have h := Nat.prod_primeFactors_pow_factorization hn0
    rw [hS] at h
    conv_lhs => rw [h]
    simp only [Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 7} : Finset ℕ)),
      Finset.prod_insert (by decide : (5 : ℕ) ∉ ({7} : Finset ℕ)),
      Finset.prod_singleton]
  have hdvd : 945 ∣ n := by
    have h945 : (945 : ℕ) = 3 ^ 3 * (5 ^ 1 * 7 ^ 1) := by norm_num
    rw [h945, hnfactor]
    apply mul_dvd_mul _ _
    · exact pow_dvd_pow 3 (by omega)
    · apply mul_dvd_mul _ _
      · exact pow_dvd_pow 5 (by omega)
      · exact pow_dvd_pow 7 (by omega)
  have hlt : 945 < n := by
    rw [hnfactor]
    have h1 : 3 ^ 4 ≤ 3 ^ n.factorization 3 := pow_le_pow_right₀ (by norm_num) ha1
    have h2 : 5 ^ 3 ≤ 5 ^ n.factorization 5 := pow_le_pow_right₀ (by norm_num) ha2
    have h3 : 7 ^ 2 ≤ 7 ^ n.factorization 7 := pow_le_pow_right₀ (by norm_num) ha3
    have hle : 3 ^ 4 * (5 ^ 3 * 7 ^ 2)
        ≤ 3 ^ n.factorization 3 * (5 ^ n.factorization 5 * 7 ^ n.factorization 7) :=
      mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity))
        (by positivity) (by positivity)
    norm_num at hle
    omega
  have hmem : 945 ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨hdvd, hn0⟩
  have hdef := hn.2 945 hmem hlt
  rw [sum_divisors_945] at hdef
  norm_num at hdef

/-- The case of prime factors {3, 5, 11}. -/
private theorem case_primeFactors_3511 (n : ℕ) (hn : IsPrimitiveNondeficient n)
    (hS : n.primeFactors = {3, 5, 11}) :
    ∃ p ∈ n.primeFactors,
      p ^ (n.factorization p + 1) < 2 * ∏ q ∈ n.primeFactors, q := by
  have hn0 : n ≠ 0 := hn.1.1
  have hR : ∏ q ∈ n.primeFactors, q = 165 := by rw [hS]; decide
  rw [hR, hS]
  by_contra hcon
  push Not at hcon
  have h3 := hcon 3 (by decide)
  have h5 := hcon 5 (by decide)
  have h11 := hcon 11 (by decide)
  have ha1 : 5 ≤ n.factorization 3 := by
    by_contra hlt
    have hle : n.factorization 3 + 1 ≤ 5 := by omega
    have hpow : 3 ^ (n.factorization 3 + 1) ≤ 3 ^ 5 :=
      pow_le_pow_right₀ (by norm_num) hle
    norm_num at hpow
    omega
  have ha2 : 3 ≤ n.factorization 5 := by
    by_contra hlt
    have hle : n.factorization 5 + 1 ≤ 3 := by omega
    have hpow : 5 ^ (n.factorization 5 + 1) ≤ 5 ^ 3 :=
      pow_le_pow_right₀ (by norm_num) hle
    norm_num at hpow
    omega
  have ha3 : 2 ≤ n.factorization 11 := by
    by_contra hlt
    have hle : n.factorization 11 + 1 ≤ 2 := by omega
    have hpow : 11 ^ (n.factorization 11 + 1) ≤ 11 ^ 2 :=
      pow_le_pow_right₀ (by norm_num) hle
    norm_num at hpow
    omega
  have hnfactor : n
      = 3 ^ n.factorization 3 * (5 ^ n.factorization 5 * 11 ^ n.factorization 11) := by
    have h := Nat.prod_primeFactors_pow_factorization hn0
    rw [hS] at h
    conv_lhs => rw [h]
    simp only [Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 11} : Finset ℕ)),
      Finset.prod_insert (by decide : (5 : ℕ) ∉ ({11} : Finset ℕ)),
      Finset.prod_singleton]
  have hdvd : 7425 ∣ n := by
    have h7425 : (7425 : ℕ) = 3 ^ 3 * (5 ^ 2 * 11 ^ 1) := by norm_num
    rw [h7425, hnfactor]
    apply mul_dvd_mul _ _
    · exact pow_dvd_pow 3 (by omega)
    · apply mul_dvd_mul _ _
      · exact pow_dvd_pow 5 (by omega)
      · exact pow_dvd_pow 11 (by omega)
  have hlt : 7425 < n := by
    rw [hnfactor]
    have h1 : 3 ^ 5 ≤ 3 ^ n.factorization 3 := pow_le_pow_right₀ (by norm_num) ha1
    have h2 : 5 ^ 3 ≤ 5 ^ n.factorization 5 := pow_le_pow_right₀ (by norm_num) ha2
    have h3 : 11 ^ 2 ≤ 11 ^ n.factorization 11 := pow_le_pow_right₀ (by norm_num) ha3
    have hle : 3 ^ 5 * (5 ^ 3 * 11 ^ 2)
        ≤ 3 ^ n.factorization 3 * (5 ^ n.factorization 5 * 11 ^ n.factorization 11) :=
      mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity))
        (by positivity) (by positivity)
    norm_num at hle
    omega
  have hmem : 7425 ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨hdvd, hn0⟩
  have hdef := hn.2 7425 hmem hlt
  rw [sum_divisors_7425] at hdef
  norm_num at hdef

/-- The case of prime factors {3, 5, 13}. -/
private theorem case_primeFactors_3513 (n : ℕ) (hn : IsPrimitiveNondeficient n)
    (hS : n.primeFactors = {3, 5, 13}) :
    ∃ p ∈ n.primeFactors,
      p ^ (n.factorization p + 1) < 2 * ∏ q ∈ n.primeFactors, q := by
  have hn0 : n ≠ 0 := hn.1.1
  have hR : ∏ q ∈ n.primeFactors, q = 195 := by rw [hS]; decide
  rw [hR, hS]
  by_contra hcon
  push Not at hcon
  have h3 := hcon 3 (by decide)
  have h5 := hcon 5 (by decide)
  have h13 := hcon 13 (by decide)
  have ha1 : 5 ≤ n.factorization 3 := by
    by_contra hlt
    have hle : n.factorization 3 + 1 ≤ 5 := by omega
    have hpow : 3 ^ (n.factorization 3 + 1) ≤ 3 ^ 5 :=
      pow_le_pow_right₀ (by norm_num) hle
    norm_num at hpow
    omega
  have ha2 : 3 ≤ n.factorization 5 := by
    by_contra hlt
    have hle : n.factorization 5 + 1 ≤ 3 := by omega
    have hpow : 5 ^ (n.factorization 5 + 1) ≤ 5 ^ 3 :=
      pow_le_pow_right₀ (by norm_num) hle
    norm_num at hpow
    omega
  have ha3 : 2 ≤ n.factorization 13 := by
    by_contra hlt
    have hle : n.factorization 13 + 1 ≤ 2 := by omega
    have hpow : 13 ^ (n.factorization 13 + 1) ≤ 13 ^ 2 :=
      pow_le_pow_right₀ (by norm_num) hle
    norm_num at hpow
    omega
  have hnfactor : n
      = 3 ^ n.factorization 3 * (5 ^ n.factorization 5 * 13 ^ n.factorization 13) := by
    have h := Nat.prod_primeFactors_pow_factorization hn0
    rw [hS] at h
    conv_lhs => rw [h]
    simp only [Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 13} : Finset ℕ)),
      Finset.prod_insert (by decide : (5 : ℕ) ∉ ({13} : Finset ℕ)),
      Finset.prod_singleton]
  have hdvd : 78975 ∣ n := by
    have h78975 : (78975 : ℕ) = 3 ^ 5 * (5 ^ 2 * 13 ^ 1) := by norm_num
    rw [h78975, hnfactor]
    apply mul_dvd_mul _ _
    · exact pow_dvd_pow 3 (by omega)
    · apply mul_dvd_mul _ _
      · exact pow_dvd_pow 5 (by omega)
      · exact pow_dvd_pow 13 (by omega)
  have hlt : 78975 < n := by
    rw [hnfactor]
    have h1 : 3 ^ 5 ≤ 3 ^ n.factorization 3 := pow_le_pow_right₀ (by norm_num) ha1
    have h2 : 5 ^ 3 ≤ 5 ^ n.factorization 5 := pow_le_pow_right₀ (by norm_num) ha2
    have h3 : 13 ^ 2 ≤ 13 ^ n.factorization 13 := pow_le_pow_right₀ (by norm_num) ha3
    have hle : 3 ^ 5 * (5 ^ 3 * 13 ^ 2)
        ≤ 3 ^ n.factorization 3 * (5 ^ n.factorization 5 * 13 ^ n.factorization 13) :=
      mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity))
        (by positivity) (by positivity)
    norm_num at hle
    omega
  have hmem : 78975 ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨hdvd, hn0⟩
  have hdef := hn.2 78975 hmem hlt
  rw [sum_divisors_78975] at hdef
  norm_num at hdef

/-- Odd primitive non-deficient numbers with three prime factors have a small component. -/
private theorem exists_small_three (n : ℕ) (hno : Odd n)
    (hn : IsPrimitiveNondeficient n) (hk : n.primeFactors.card = 3) :
    ∃ p ∈ n.primeFactors,
      p ^ (n.factorization p + 1) < 2 * ∏ q ∈ n.primeFactors, q := by
  rcases card_three_primeFactors n hno hn hk with hS | hS | hS
  · exact case_primeFactors_357 n hn hS
  · exact case_primeFactors_3511 n hn hS
  · exact case_primeFactors_3513 n hn hS

/-- Divisor sum of 3^7 * 7^4 * 13^3 * 19^2. -/
private theorem sum_divisors_4164647056479 :
    ∑ d ∈ Nat.divisors 4164647056479, d = 8330841758400 := by
  have h1 : (4164647056479 : ℕ) = 5250987 * 793117 := by norm_num
  have hc1 : Nat.Coprime 5250987 793117 := by decide
  have hA : (5250987 : ℕ) = 2187 * 2401 := by norm_num
  have hcA : Nat.Coprime 2187 2401 := by decide
  have h2187 : (2187 : ℕ) = 3 ^ 7 := by norm_num
  have h2401 : (2401 : ℕ) = 7 ^ 4 := by norm_num
  have hB : (793117 : ℕ) = 2197 * 361 := by norm_num
  have hcB : Nat.Coprime 2197 361 := by decide
  have h2197 : (2197 : ℕ) = 13 ^ 3 := by norm_num
  have h361 : (361 : ℕ) = 19 ^ 2 := by norm_num
  rw [h1, hc1.sum_divisors_mul, hA, hcA.sum_divisors_mul, h2187, h2401,
    hB, hcB.sum_divisors_mul, h2197, h361,
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 13),
    Nat.sum_divisors_prime_pow (by decide : Nat.Prime 19)]
  decide

/-- The case of prime factors {3, 7, 13, 19}. -/
private theorem case_primeFactors_371319 (n : ℕ) (hn : IsPrimitiveNondeficient n)
    (hS : n.primeFactors = {3, 7, 13, 19}) :
    ∃ p ∈ n.primeFactors,
      p ^ (n.factorization p + 1) < 2 * ∏ q ∈ n.primeFactors, q := by
  have hn0 : n ≠ 0 := hn.1.1
  have hR : ∏ q ∈ n.primeFactors, q = 5187 := by rw [hS]; decide
  rw [hR, hS]
  by_contra hcon
  push Not at hcon
  have h3 := hcon 3 (by decide)
  have h7 := hcon 7 (by decide)
  have h13 := hcon 13 (by decide)
  have h19 := hcon 19 (by decide)
  have ha1 : 8 ≤ n.factorization 3 := by
    by_contra hlt
    have hle : n.factorization 3 + 1 ≤ 8 := by omega
    have hpow : 3 ^ (n.factorization 3 + 1) ≤ 3 ^ 8 :=
      pow_le_pow_right₀ (by norm_num) hle
    norm_num at hpow
    omega
  have ha2 : 4 ≤ n.factorization 7 := by
    by_contra hlt
    have hle : n.factorization 7 + 1 ≤ 4 := by omega
    have hpow : 7 ^ (n.factorization 7 + 1) ≤ 7 ^ 4 :=
      pow_le_pow_right₀ (by norm_num) hle
    norm_num at hpow
    omega
  have ha3 : 3 ≤ n.factorization 13 := by
    by_contra hlt
    have hle : n.factorization 13 + 1 ≤ 3 := by omega
    have hpow : 13 ^ (n.factorization 13 + 1) ≤ 13 ^ 3 :=
      pow_le_pow_right₀ (by norm_num) hle
    norm_num at hpow
    omega
  have ha4 : 3 ≤ n.factorization 19 := by
    by_contra hlt
    have hle : n.factorization 19 + 1 ≤ 3 := by omega
    have hpow : 19 ^ (n.factorization 19 + 1) ≤ 19 ^ 3 :=
      pow_le_pow_right₀ (by norm_num) hle
    norm_num at hpow
    omega
  have hnfactor : n = 3 ^ n.factorization 3
      * (7 ^ n.factorization 7 * (13 ^ n.factorization 13 * 19 ^ n.factorization 19)) := by
    have h := Nat.prod_primeFactors_pow_factorization hn0
    rw [hS] at h
    conv_lhs => rw [h]
    simp only [Finset.prod_insert (by decide : (3 : ℕ) ∉ ({7, 13, 19} : Finset ℕ)),
      Finset.prod_insert (by decide : (7 : ℕ) ∉ ({13, 19} : Finset ℕ)),
      Finset.prod_insert (by decide : (13 : ℕ) ∉ ({19} : Finset ℕ)),
      Finset.prod_singleton]
  have hdvd : 4164647056479 ∣ n := by
    have hD : (4164647056479 : ℕ) = 3 ^ 7 * (7 ^ 4 * (13 ^ 3 * 19 ^ 2)) := by norm_num
    rw [hD, hnfactor]
    apply mul_dvd_mul _ _
    · exact pow_dvd_pow 3 (by omega)
    · apply mul_dvd_mul _ _
      · exact pow_dvd_pow 7 (by omega)
      · apply mul_dvd_mul _ _
        · exact pow_dvd_pow 13 (by omega)
        · exact pow_dvd_pow 19 (by omega)
  have hlt : 4164647056479 < n := by
    rw [hnfactor]
    have h1 : 3 ^ 8 ≤ 3 ^ n.factorization 3 := pow_le_pow_right₀ (by norm_num) ha1
    have h2 : 7 ^ 4 ≤ 7 ^ n.factorization 7 := pow_le_pow_right₀ (by norm_num) ha2
    have h3 : 13 ^ 3 ≤ 13 ^ n.factorization 13 := pow_le_pow_right₀ (by norm_num) ha3
    have h4 : 19 ^ 3 ≤ 19 ^ n.factorization 19 := pow_le_pow_right₀ (by norm_num) ha4
    have hle : 3 ^ 8 * (7 ^ 4 * (13 ^ 3 * 19 ^ 3))
        ≤ 3 ^ n.factorization 3
          * (7 ^ n.factorization 7 * (13 ^ n.factorization 13 * 19 ^ n.factorization 19)) :=
      mul_le_mul h1 (mul_le_mul h2 (mul_le_mul h3 h4 (by positivity) (by positivity))
        (by positivity) (by positivity)) (by positivity) (by positivity)
    norm_num at hle
    omega
  have hmem : 4164647056479 ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨hdvd, hn0⟩
  have hdef := hn.2 4164647056479 hmem hlt
  rw [sum_divisors_4164647056479] at hdef
  norm_num at hdef

/-- Puchta's lemma yields the goal once the excess over twice the phi-product is large. -/
private theorem puchta_gives_goal (n : ℕ) (hn : IsPrimitiveNondeficient n)
    (hk4 : n.primeFactors.card = 4)
    (h3mem : 3 ∈ n.primeFactors) (h3min : ∀ q ∈ n.primeFactors, 3 ≤ q)
    (hH2 : 2 < abundancySup n) (hH3 : abundancySup n < 3)
    (hR10 : 10 ≤ ∏ q ∈ n.primeFactors, q)
    (h5 : 5 ≤ ∏ q ∈ n.primeFactors, q - 2 * ∏ p ∈ n.primeFactors, (p - 1)) :
    ∃ p ∈ n.primeFactors,
      p ^ (n.factorization p + 1) < 2 * ∏ q ∈ n.primeFactors, q := by
  have hPhi0 : (0 : ℚ) < ((∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℚ) := by
    have hpos : 0 < ∏ p ∈ n.primeFactors, (p - 1) := by
      apply Finset.prod_pos
      intro p hp
      have h2 := (Nat.mem_primeFactors.mp hp).1.two_le
      omega
    exact_mod_cast hpos
  have hR0 : (0 : ℚ) < ((∏ q ∈ n.primeFactors, q : ℕ) : ℚ) := by
    have hpos : 0 < ∏ q ∈ n.primeFactors, q := by omega
    exact_mod_cast hpos
  have h5Q : (5 : ℚ)
      ≤ ((∏ q ∈ n.primeFactors, q : ℕ) : ℚ)
        - 2 * ((∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℚ) := by
    have hle : 2 * ∏ p ∈ n.primeFactors, (p - 1) ≤ ∏ q ∈ n.primeFactors, q := by
      omega
    have hcast : (((∏ q ∈ n.primeFactors, q - 2 * ∏ p ∈ n.primeFactors, (p - 1) : ℕ)) : ℚ)
        = ((∏ q ∈ n.primeFactors, q : ℕ) : ℚ)
          - 2 * ((∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℚ) := by
      rw [Nat.cast_sub hle]
      push_cast
      ring
    rw [← hcast]
    exact_mod_cast h5
  have hα0 : (0 : ℚ) < abundancySup n - 2 := by linarith
  have hα1 : abundancySup n - 2 < 1 := by linarith
  have hH : 2 + (abundancySup n - 2) ≤ abundancySup n := by linarith
  obtain ⟨p, hp, hlt⟩ := exists_pow_factorization_add_one_lt_max n 3 hn h3mem h3min
    (by simp [hk4]) (abundancySup n - 2) hα0 hα1 hH
  rw [hk4] at hlt
  norm_num at hlt
  have h18 : 18 / (abundancySup n - 2)
      ≤ 2 * ((∏ q ∈ n.primeFactors, q : ℕ) : ℚ) := by
    rw [div_le_iff₀ hα0]
    have heq : (abundancySup n - 2) * ((∏ q ∈ n.primeFactors, q : ℕ) : ℚ)
        = abundancySup n
          * (((∏ q ∈ n.primeFactors, q : ℕ) : ℚ)
            - 2 * ((∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℚ)) := by
      have hdiv : abundancySup n = ((∏ q ∈ n.primeFactors, q : ℕ) : ℚ)
          / ((∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℚ) := by
        have hcast : ∀ p ∈ n.primeFactors, ((p : ℚ) - 1) = (((p - 1 : ℕ)) : ℚ) := by
          intro p hp
          have hpp := (Nat.mem_primeFactors.mp hp).1
          rw [Nat.cast_sub hpp.one_le]
          simp
        simp only [abundancySup, Finset.prod_div_distrib]
        congr 1
        · exact (Nat.cast_prod _ _).symm
        · rw [Nat.cast_prod]
          apply Finset.prod_congr rfl
          intro p hp
          exact hcast p hp
      rw [hdiv]
      field_simp
    have hgt : (10 : ℚ) < abundancySup n
        * (((∏ q ∈ n.primeFactors, q : ℕ) : ℚ)
          - 2 * ((∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℚ)) := by
      calc (10 : ℚ) = 2 * 5 := by norm_num
        _ ≤ 2 * (((∏ q ∈ n.primeFactors, q : ℕ) : ℚ)
            - 2 * ((∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℚ)) :=
          mul_le_mul_of_nonneg_left h5Q (by norm_num)
        _ < abundancySup n * (((∏ q ∈ n.primeFactors, q : ℕ) : ℚ)
            - 2 * ((∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℚ)) :=
          mul_lt_mul_of_pos_right hH2 (by linarith)
    have h9 : (9 : ℚ)
        < ((∏ q ∈ n.primeFactors, q : ℕ) : ℚ) * (abundancySup n - 2) := by
      linarith [heq, hgt]
    linarith [h9]
  have h20 : (20 : ℚ) ≤ 2 * ((∏ q ∈ n.primeFactors, q : ℕ) : ℚ) := by
    have h10 : (10 : ℚ) ≤ ((∏ q ∈ n.primeFactors, q : ℕ) : ℚ) := by
      exact_mod_cast hR10
    linarith
  have hcast : ((p ^ (n.factorization p + 1) : ℕ) : ℚ)
      < 2 * ((∏ q ∈ n.primeFactors, q : ℕ) : ℚ) := by
    rcases hlt with h | h
    · have h1 : ((p ^ (n.factorization p + 1) : ℕ) : ℚ)
          < 18 / (abundancySup n - 2) := by
        exact_mod_cast h
      exact lt_of_lt_of_le h1 h18
    · have h2 : ((p ^ (n.factorization p + 1) : ℕ) : ℚ) < 20 := by
        exact_mod_cast h
      exact lt_of_lt_of_le h2 h20
  have hfin : p ^ (n.factorization p + 1) < 2 * ∏ q ∈ n.primeFactors, q := by
    exact_mod_cast hcast
  exact ⟨p, hp, hfin⟩

/-- 253 is not prime. -/
private theorem not_prime_253 : ¬ Nat.Prime 253 := by
  intro hp
  have h : (11 : ℕ) ∣ 253 := by norm_num
  rcases (Nat.dvd_prime hp).mp h with h1 | h1 <;> norm_num at h1

/-- 255 is not prime. -/
private theorem not_prime_255 : ¬ Nat.Prime 255 := by
  intro hp
  have h : (5 : ℕ) ∣ 255 := by norm_num
  rcases (Nat.dvd_prime hp).mp h with h1 | h1 <;> norm_num at h1

/-- Odd primitive non-deficient numbers with four prime factors have a small component. -/
private theorem exists_small_four (n : ℕ) (hno : Odd n)
    (hn : IsPrimitiveNondeficient n) (hk : n.primeFactors.card = 4) :
    ∃ p ∈ n.primeFactors,
      p ^ (n.factorization p + 1) < 2 * ∏ q ∈ n.primeFactors, q := by
  obtain ⟨h3mem, h3min⟩ := mem_three_of_card_three_or_four n hno hn (Or.inr hk)
  have hH2 : 2 < abundancySup n := by
    have hnpos : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn.1.1
    have hindex : 2 ≤ abundancyIndex n := by
      rw [abundancyIndex, le_div_iff₀ hnpos]
      exact_mod_cast hn.1.2
    apply hindex.trans_lt
    have hprod : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
      have h : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Nat.prod_primeFactors_pow_factorization hn.1.1
      simpa only [Nat.cast_prod, Nat.cast_pow] using congrArg (fun m : ℕ => (m : ℚ)) h
    rw [abundancyIndex, Nat.sum_divisors hn.1.1, hprod]
    simp only [Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Finset.prod_div_distrib, abundancySup]
    refine Finset.prod_lt_prod_of_nonempty₀ ?_ ?_ ⟨3, h3mem⟩
    · intro p hp
      have hp0 : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      apply div_pos _ (pow_pos hp0 _)
      exact Finset.sum_pos (fun i _ => pow_pos hp0 i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    · intro p hp
      have hp1 : (1 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      rw [div_lt_div_iff₀ (pow_pos (zero_lt_one.trans hp1) _) (sub_pos.mpr hp1),
        geom_sum_mul, pow_succ']
      exact sub_lt_self _ zero_lt_one
  have hne4 : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  have hvalid := radical_gt_two_mul_phi n hn.1 hne4
  have hTcard : (n.primeFactors.erase 3).card = 3 := by
    rw [Finset.card_erase_of_mem h3mem, hk]
  have hTne : (n.primeFactors.erase 3).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q₁, hq₁T, hq₁min⟩ : ∃ q₁, q₁ ∈ n.primeFactors.erase 3
      ∧ ∀ p ∈ n.primeFactors.erase 3, q₁ ≤ p :=
    ⟨_, Finset.min'_mem _ hTne, fun p hp => Finset.min'_le _ _ hp⟩
  have hq₁S : q₁ ∈ n.primeFactors := Finset.mem_of_mem_erase hq₁T
  have hq₁ne3 : q₁ ≠ 3 := Finset.ne_of_mem_erase hq₁T
  have hq₁ge5 : 5 ≤ q₁ := five_le_of_mem_erase_three n q₁ hno hq₁S hq₁ne3
  have hq₁odd := hno.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq₁S)
  have hq₁prime : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁S
  have hUcard : ((n.primeFactors.erase 3).erase q₁).card = 2 := by
    rw [Finset.card_erase_of_mem hq₁T, hTcard]
  obtain ⟨u₁, u₂, hult, hU⟩ : ∃ a b : ℕ, a < b
      ∧ (n.primeFactors.erase 3).erase q₁ = {a, b} := by
    obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.mp hUcard
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, h⟩
    · exact ⟨b, a, hgt, h.trans (Finset.pair_comm _ _)⟩
  have hu₁T : u₁ ∈ n.primeFactors.erase 3 :=
    Finset.mem_of_mem_erase (hU.symm ▸ Finset.mem_insert_self u₁ {u₂})
  have hu₂T : u₂ ∈ n.primeFactors.erase 3 :=
    Finset.mem_of_mem_erase (hU.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))
  have hu₁S : u₁ ∈ n.primeFactors := Finset.mem_of_mem_erase hu₁T
  have hu₂S : u₂ ∈ n.primeFactors := Finset.mem_of_mem_erase hu₂T
  have hu₁ne3 : u₁ ≠ 3 := Finset.ne_of_mem_erase hu₁T
  have hu₂ne3 : u₂ ≠ 3 := Finset.ne_of_mem_erase hu₂T
  have hu₁neq : u₁ ≠ q₁ := Finset.ne_of_mem_erase
    (hU.symm ▸ Finset.mem_insert_self u₁ {u₂})
  have hu₂neq : u₂ ≠ q₁ := Finset.ne_of_mem_erase
    (hU.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))
  have hq₁u₁ : q₁ ≤ u₁ := hq₁min u₁ hu₁T
  have hq₁u₂ : q₁ ≤ u₂ := hq₁min u₂ hu₂T
  have hu₁odd := hno.of_dvd_nat (Nat.dvd_of_mem_primeFactors hu₁S)
  have hu₂odd := hno.of_dvd_nat (Nat.dvd_of_mem_primeFactors hu₂S)
  have hu₁prime : u₁.Prime := Nat.prime_of_mem_primeFactors hu₁S
  have hu₂prime : u₂.Prime := Nat.prime_of_mem_primeFactors hu₂S
  have hu₁ge7 : 7 ≤ u₁ := by
    obtain ⟨a, ha⟩ := hu₁odd
    obtain ⟨b, hb⟩ := hq₁odd
    omega
  have hu₂ge11 : 11 ≤ u₂ := by
    by_contra hlt
    have hub : u₂ ≤ 10 := by omega
    obtain ⟨m, hm⟩ := hu₂odd
    have hu₂eq9 : u₂ = 9 := by omega
    rw [hu₂eq9] at hu₂prime
    exact absurd hu₂prime (by decide)
  have hH3eq := abundancySup_eq_three_mul n h3mem
  have hTgt : (4 : ℚ) / 3
      < ∏ p ∈ n.primeFactors.erase 3, (p : ℚ) / ((p : ℚ) - 1) := by
    have h := hH2
    rw [hH3eq] at h
    linarith
  have hnnT : ∀ p ∈ n.primeFactors.erase 3, 0 ≤ (p : ℚ) / ((p : ℚ) - 1) := by
    intro p hp
    have hpS := Finset.mem_of_mem_erase hp
    have h2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hpS).two_le
    exact (prime_ratio_pos h2).le
  have hleT : ∀ p ∈ n.primeFactors.erase 3,
      (p : ℚ) / ((p : ℚ) - 1) ≤ (q₁ : ℚ) / ((q₁ : ℚ) - 1) := by
    intro p hp
    have h1 : (1 : ℚ) < (q₁ : ℚ) := by exact_mod_cast (by omega : 1 < q₁)
    have hsr : (q₁ : ℚ) ≤ (p : ℚ) := by exact_mod_cast hq₁min p hp
    rw [div_le_div_iff₀ (sub_pos.mpr (h1.trans_le hsr)) (sub_pos.mpr h1)]
    linarith
  have hcube : (4 : ℚ) / 3 < ((q₁ : ℚ) / ((q₁ : ℚ) - 1)) ^ 3 := by
    have h := Finset.prod_le_prod₀ hnnT hleT
    rw [Finset.prod_const, hTcard] at h
    linarith [hTgt, h]
  have hq₁lt11 : q₁ < 11 := by
    by_contra hcon
    have hge : 11 ≤ q₁ := Nat.le_of_not_lt hcon
    have hle : (q₁ : ℚ) / ((q₁ : ℚ) - 1) ≤ 11 / 10 := by
      have hs : (1 : ℚ) < 11 := by norm_num
      have hsr : (11 : ℚ) ≤ (q₁ : ℚ) := by exact_mod_cast hge
      have h : (q₁ : ℚ) / ((q₁ : ℚ) - 1) ≤ (11 : ℚ) / ((11 : ℚ) - 1) := by
        rw [div_le_div_iff₀ (sub_pos.mpr (hs.trans_le hsr)) (sub_pos.mpr hs)]
        linarith
      simpa only [show (11 : ℚ) - 1 = 10 by norm_num] using h
    have hcube2 : ((q₁ : ℚ) / ((q₁ : ℚ) - 1)) ^ 3 ≤ (11 / 10 : ℚ) ^ 3 :=
      pow_le_pow_left₀ (prime_ratio_pos (by omega)).le hle 3
    norm_num at hcube2
    linarith [hcube, hcube2]
  have hq₁eq : q₁ = 5 ∨ q₁ = 7 := by
    interval_cases q₁
    · exact Or.inl rfl
    · exact absurd hq₁odd (by decide)
    · exact Or.inr rfl
    · exact absurd hq₁odd (by decide)
    · exact absurd hq₁prime (by decide)
    · exact absurd hq₁odd (by decide)
  have hH4 : abundancySup n = 3 / 2 * (((q₁ : ℚ) / ((q₁ : ℚ) - 1))
      * (((u₁ : ℚ) / ((u₁ : ℚ) - 1)) * ((u₂ : ℚ) / ((u₂ : ℚ) - 1)))) := by
    have e2 := Finset.mul_prod_erase _ (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) hq₁T
    have e3 : ∏ p ∈ (n.primeFactors.erase 3).erase q₁, (p : ℚ) / ((p : ℚ) - 1)
        = ((u₁ : ℚ) / ((u₁ : ℚ) - 1)) * ((u₂ : ℚ) / ((u₂ : ℚ) - 1)) := by
      rw [hU]
      exact Finset.prod_pair hult.ne
    rw [hH3eq, ← e2, e3]
  have hRform : ∏ q ∈ n.primeFactors, q = 3 * (q₁ * (u₁ * u₂)) := by
    have e1 := Finset.mul_prod_erase _ (fun q : ℕ => (q : ℕ)) h3mem
    have e2 := Finset.mul_prod_erase _ (fun q : ℕ => (q : ℕ)) hq₁T
    have e3 : ∏ q ∈ (n.primeFactors.erase 3).erase q₁, q = u₁ * u₂ := by
      rw [hU]
      exact Finset.prod_pair hult.ne
    rw [← e1, ← e2, e3]
  have hPform : ∏ p ∈ n.primeFactors, (p - 1)
      = 2 * ((q₁ - 1) * ((u₁ - 1) * (u₂ - 1))) := by
    have e1 := Finset.mul_prod_erase _ (fun p : ℕ => (p - 1)) h3mem
    have e2 := Finset.mul_prod_erase _ (fun p : ℕ => (p - 1)) hq₁T
    have e3 : ∏ p ∈ (n.primeFactors.erase 3).erase q₁, (p - 1)
        = (u₁ - 1) * (u₂ - 1) := by
      rw [hU]
      exact Finset.prod_pair hult.ne
    rw [← e1, ← e2, e3]
  have hH3 : abundancySup n < 3 := by
    have e1 : (q₁ : ℚ) / ((q₁ : ℚ) - 1) ≤ 5 / 4 := by
      have hs : (1 : ℚ) < 5 := by norm_num
      have hsr : (5 : ℚ) ≤ (q₁ : ℚ) := by exact_mod_cast hq₁ge5
      have h : (q₁ : ℚ) / ((q₁ : ℚ) - 1) ≤ (5 : ℚ) / ((5 : ℚ) - 1) := by
        rw [div_le_div_iff₀ (sub_pos.mpr (hs.trans_le hsr)) (sub_pos.mpr hs)]
        linarith
      simpa only [show (5 : ℚ) - 1 = 4 by norm_num] using h
    have e2 : (u₁ : ℚ) / ((u₁ : ℚ) - 1) ≤ 7 / 6 := by
      have hs : (1 : ℚ) < 7 := by norm_num
      have hsr : (7 : ℚ) ≤ (u₁ : ℚ) := by exact_mod_cast hu₁ge7
      have h : (u₁ : ℚ) / ((u₁ : ℚ) - 1) ≤ (7 : ℚ) / ((7 : ℚ) - 1) := by
        rw [div_le_div_iff₀ (sub_pos.mpr (hs.trans_le hsr)) (sub_pos.mpr hs)]
        linarith
      simpa only [show (7 : ℚ) - 1 = 6 by norm_num] using h
    have e3 : (u₂ : ℚ) / ((u₂ : ℚ) - 1) ≤ 11 / 10 := by
      have hs : (1 : ℚ) < 11 := by norm_num
      have hsr : (11 : ℚ) ≤ (u₂ : ℚ) := by exact_mod_cast hu₂ge11
      have h : (u₂ : ℚ) / ((u₂ : ℚ) - 1) ≤ (11 : ℚ) / ((11 : ℚ) - 1) := by
        rw [div_le_div_iff₀ (sub_pos.mpr (hs.trans_le hsr)) (sub_pos.mpr hs)]
        linarith
      simpa only [show (11 : ℚ) - 1 = 10 by norm_num] using h
    have n1 : (0 : ℚ) ≤ (q₁ : ℚ) / ((q₁ : ℚ) - 1) :=
      (prime_ratio_pos (by omega)).le
    have n2 : (0 : ℚ) ≤ (u₁ : ℚ) / ((u₁ : ℚ) - 1) :=
      (prime_ratio_pos (by omega)).le
    have n3 : (0 : ℚ) ≤ (u₂ : ℚ) / ((u₂ : ℚ) - 1) :=
      (prime_ratio_pos (by omega)).le
    have mid : ((u₁ : ℚ) / ((u₁ : ℚ) - 1)) * ((u₂ : ℚ) / ((u₂ : ℚ) - 1))
        ≤ (7 / 6) * (11 / 10) :=
      mul_le_mul e2 e3 n3 (by norm_num)
    have inner : ((q₁ : ℚ) / ((q₁ : ℚ) - 1))
          * (((u₁ : ℚ) / ((u₁ : ℚ) - 1)) * ((u₂ : ℚ) / ((u₂ : ℚ) - 1)))
        ≤ (5 / 4) * ((7 / 6) * (11 / 10)) :=
      mul_le_mul e1 mid (mul_nonneg n2 n3) (by norm_num)
    have hle : (3 : ℚ) / 2 * (((q₁ : ℚ) / ((q₁ : ℚ) - 1))
          * (((u₁ : ℚ) / ((u₁ : ℚ) - 1)) * ((u₂ : ℚ) / ((u₂ : ℚ) - 1))))
        ≤ 77 / 32 := by
      calc (3 : ℚ) / 2 * (((q₁ : ℚ) / ((q₁ : ℚ) - 1))
              * (((u₁ : ℚ) / ((u₁ : ℚ) - 1)) * ((u₂ : ℚ) / ((u₂ : ℚ) - 1))))
          ≤ (3 : ℚ) / 2 * ((5 / 4) * ((7 / 6) * (11 / 10))) :=
            mul_le_mul_of_nonneg_left inner (by norm_num)
        _ = 77 / 32 := by norm_num
    rw [hH4]
    linarith [hle]
  have hR10 : 10 ≤ ∏ q ∈ n.primeFactors, q := by
    rw [hRform]
    have e1 : (7 : ℕ) * 11 ≤ u₁ * u₂ :=
      mul_le_mul (by omega) (by omega) (Nat.zero_le _) (Nat.zero_le _)
    have e2 : 5 * (7 * 11) ≤ q₁ * (u₁ * u₂) :=
      mul_le_mul (by omega) e1 (Nat.zero_le _) (Nat.zero_le _)
    have e3 : 3 * (5 * (7 * 11)) ≤ 3 * (q₁ * (u₁ * u₂)) :=
      mul_le_mul (by omega) e2 (Nat.zero_le _) (Nat.zero_le _)
    norm_num at e3
    omega
  rcases hq₁eq with rfl | rfl
  · have hH5 : abundancySup n = 3 / 2
        * (5 / 4 * (((u₁ : ℚ) / ((u₁ : ℚ) - 1)) * ((u₂ : ℚ) / ((u₂ : ℚ) - 1)))) := by
      rw [hH4]
      norm_num
    have hUU : (16 : ℚ) / 15
        < ((u₁ : ℚ) / ((u₁ : ℚ) - 1)) * ((u₂ : ℚ) / ((u₂ : ℚ) - 1)) := by
      have h := hH2
      rw [hH5] at h
      linarith
    have hf1pos : 0 < (u₁ : ℚ) / ((u₁ : ℚ) - 1) := prime_ratio_pos (by omega)
    have hmono : (u₂ : ℚ) / ((u₂ : ℚ) - 1) ≤ (u₁ : ℚ) / ((u₁ : ℚ) - 1) := by
      have h1 : (1 : ℚ) < (u₁ : ℚ) := by exact_mod_cast (by omega : 1 < u₁)
      have hsr : (u₁ : ℚ) ≤ (u₂ : ℚ) := by exact_mod_cast hult.le
      rw [div_le_div_iff₀ (sub_pos.mpr (h1.trans_le hsr)) (sub_pos.mpr h1)]
      linarith
    have hsqU : (16 : ℚ) / 15 < ((u₁ : ℚ) / ((u₁ : ℚ) - 1)) ^ 2 := by
      have hle : ((u₁ : ℚ) / ((u₁ : ℚ) - 1)) * ((u₂ : ℚ) / ((u₂ : ℚ) - 1))
          ≤ ((u₁ : ℚ) / ((u₁ : ℚ) - 1)) ^ 2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left hmono hf1pos.le
      exact lt_of_lt_of_le hUU hle
    have hu₁lt37 : u₁ < 37 := by
      by_contra hcon
      have hge : 37 ≤ u₁ := Nat.le_of_not_lt hcon
      have hle : (u₁ : ℚ) / ((u₁ : ℚ) - 1) ≤ 37 / 36 := by
        have hs : (1 : ℚ) < 37 := by norm_num
        have hsr : (37 : ℚ) ≤ (u₁ : ℚ) := by exact_mod_cast hge
        have h : (u₁ : ℚ) / ((u₁ : ℚ) - 1) ≤ (37 : ℚ) / ((37 : ℚ) - 1) := by
          rw [div_le_div_iff₀ (sub_pos.mpr (hs.trans_le hsr)) (sub_pos.mpr hs)]
          linarith
        simpa only [show (37 : ℚ) - 1 = 36 by norm_num] using h
      have hsq2 : ((u₁ : ℚ) / ((u₁ : ℚ) - 1)) ^ 2 ≤ (37 / 36 : ℚ) ^ 2 :=
        pow_le_pow_left₀ hf1pos.le hle 2
      norm_num at hsq2
      linarith [hsqU, hsq2]
    have hu₁mem : u₁ = 7 ∨ u₁ = 11 ∨ u₁ = 13 ∨ u₁ = 17 ∨ u₁ = 19 ∨ u₁ = 23
        ∨ u₁ = 29 ∨ u₁ = 31 := by
      interval_cases u₁
      · decide
      · exact absurd hu₁odd (by decide)
      · exact absurd hu₁prime (by decide)
      · exact absurd hu₁odd (by decide)
      · decide
      · exact absurd hu₁odd (by decide)
      · decide
      · exact absurd hu₁odd (by decide)
      · exact absurd hu₁prime (by decide)
      · exact absurd hu₁odd (by decide)
      · decide
      · exact absurd hu₁odd (by decide)
      · decide
      · exact absurd hu₁odd (by decide)
      · exact absurd hu₁prime (by decide)
      · exact absurd hu₁odd (by decide)
      · decide
      · exact absurd hu₁odd (by decide)
      · exact absurd hu₁prime (by decide)
      · exact absurd hu₁odd (by decide)
      · exact absurd hu₁prime (by decide)
      · exact absurd hu₁odd (by decide)
      · decide
      · exact absurd hu₁odd (by decide)
      · decide
      · exact absurd hu₁odd (by decide)
      · exact absurd hu₁prime (by decide)
      · exact absurd hu₁odd (by decide)
      · exact absurd hu₁prime (by decide)
      · exact absurd hu₁odd (by decide)
    rcases hu₁mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hRC : ∏ q ∈ n.primeFactors, q = 105 * u₂ := by
        rw [hRform]
        ring
      have hPC : ∏ p ∈ n.primeFactors, (p - 1) = 48 * (u₂ - 1) := by
        rw [hPform]
        norm_num
        ring
      have hdiff : ∏ q ∈ n.primeFactors, q - 2 * ∏ p ∈ n.primeFactors, (p - 1)
          = 9 * u₂ + 96 := by
        omega
      have hu₂ge9 : 9 ≤ u₂ := by
        obtain ⟨m, hm⟩ := hu₂odd
        omega
      have h5 : 5 ≤ ∏ q ∈ n.primeFactors, q
          - 2 * ∏ p ∈ n.primeFactors, (p - 1) := by
        omega
      exact puchta_gives_goal n hn hk h3mem h3min hH2 hH3 hR10 h5
    · have hRC : ∏ q ∈ n.primeFactors, q = 165 * u₂ := by
        rw [hRform]
        ring
      have hPC : ∏ p ∈ n.primeFactors, (p - 1) = 80 * (u₂ - 1) := by
        rw [hPform]
        norm_num
        ring
      have hdiff : ∏ q ∈ n.primeFactors, q - 2 * ∏ p ∈ n.primeFactors, (p - 1)
          = 5 * u₂ + 160 := by
        omega
      have hu₂ge13 : 13 ≤ u₂ := by
        obtain ⟨m, hm⟩ := hu₂odd
        omega
      have h5 : 5 ≤ ∏ q ∈ n.primeFactors, q
          - 2 * ∏ p ∈ n.primeFactors, (p - 1) := by
        omega
      exact puchta_gives_goal n hn hk h3mem h3min hH2 hH3 hR10 h5
    · have hRC : ∏ q ∈ n.primeFactors, q = 195 * u₂ := by
        rw [hRform]
        ring
      have hPC : ∏ p ∈ n.primeFactors, (p - 1) = 96 * (u₂ - 1) := by
        rw [hPform]
        norm_num
        ring
      have hdiff : ∏ q ∈ n.primeFactors, q - 2 * ∏ p ∈ n.primeFactors, (p - 1)
          = 3 * u₂ + 192 := by
        omega
      have hu₂ge15 : 15 ≤ u₂ := by
        obtain ⟨m, hm⟩ := hu₂odd
        omega
      have h5 : 5 ≤ ∏ q ∈ n.primeFactors, q
          - 2 * ∏ p ∈ n.primeFactors, (p - 1) := by
        omega
      exact puchta_gives_goal n hn hk h3mem h3min hH2 hH3 hR10 h5
    · have hRC : ∏ q ∈ n.primeFactors, q = 255 * u₂ := by
        rw [hRform]
        ring
      have hPC : ∏ p ∈ n.primeFactors, (p - 1) = 128 * (u₂ - 1) := by
        rw [hPform]
        norm_num
        ring
      have hdiff : ∏ q ∈ n.primeFactors, q - 2 * ∏ p ∈ n.primeFactors, (p - 1)
          = 256 - u₂ := by
        omega
      have hub : u₂ < 256 := by omega
      have h5 : 5 ≤ ∏ q ∈ n.primeFactors, q
          - 2 * ∏ p ∈ n.primeFactors, (p - 1) := by
        by_contra hlt
        have hlt' : 256 - u₂ < 5 := by omega
        have hlb : 251 < u₂ := by omega
        interval_cases u₂
        · exact absurd hu₂odd (by decide)
        · exact absurd hu₂prime not_prime_253
        · exact absurd hu₂odd (by decide)
        · exact absurd hu₂prime not_prime_255
      exact puchta_gives_goal n hn hk h3mem h3min hH2 hH3 hR10 h5
    · have hRC : ∏ q ∈ n.primeFactors, q = 285 * u₂ := by
        rw [hRform]
        ring
      have hPC : ∏ p ∈ n.primeFactors, (p - 1) = 144 * (u₂ - 1) := by
        rw [hPform]
        norm_num
        ring
      have hdiff : ∏ q ∈ n.primeFactors, q - 2 * ∏ p ∈ n.primeFactors, (p - 1)
          = 288 - 3 * u₂ := by
        omega
      have h5 : 5 ≤ ∏ q ∈ n.primeFactors, q
          - 2 * ∏ p ∈ n.primeFactors, (p - 1) := by
        by_contra hlt
        have hu2eq : u₂ = 95 := by omega
        rw [hu2eq] at hu₂prime
        exact absurd hu₂prime (by decide)
      exact puchta_gives_goal n hn hk h3mem h3min hH2 hH3 hR10 h5
    · have hRC : ∏ q ∈ n.primeFactors, q = 345 * u₂ := by
        rw [hRform]
        ring
      have hPC : ∏ p ∈ n.primeFactors, (p - 1) = 176 * (u₂ - 1) := by
        rw [hPform]
        norm_num
        ring
      have hdiff : ∏ q ∈ n.primeFactors, q - 2 * ∏ p ∈ n.primeFactors, (p - 1)
          = 352 - 7 * u₂ := by
        omega
      have h5 : 5 ≤ ∏ q ∈ n.primeFactors, q
          - 2 * ∏ p ∈ n.primeFactors, (p - 1) := by
        by_contra hlt
        have hu2eq : u₂ = 50 := by omega
        rw [hu2eq] at hu₂odd
        exact absurd hu₂odd (by decide)
      exact puchta_gives_goal n hn hk h3mem h3min hH2 hH3 hR10 h5
    · have hRC : ∏ q ∈ n.primeFactors, q = 435 * u₂ := by
        rw [hRform]
        ring
      have hPC : ∏ p ∈ n.primeFactors, (p - 1) = 224 * (u₂ - 1) := by
        rw [hPform]
        norm_num
        ring
      have hdiff : ∏ q ∈ n.primeFactors, q - 2 * ∏ p ∈ n.primeFactors, (p - 1)
          = 448 - 13 * u₂ := by
        omega
      have h5 : 5 ≤ ∏ q ∈ n.primeFactors, q
          - 2 * ∏ p ∈ n.primeFactors, (p - 1) := by
        by_contra hlt
        omega
      exact puchta_gives_goal n hn hk h3mem h3min hH2 hH3 hR10 h5
    · have hRC : ∏ q ∈ n.primeFactors, q = 465 * u₂ := by
        rw [hRform]
        ring
      have hPC : ∏ p ∈ n.primeFactors, (p - 1) = 240 * (u₂ - 1) := by
        rw [hPform]
        norm_num
        ring
      omega
  · have hH7 : abundancySup n = 3 / 2
        * (7 / 6 * (((u₁ : ℚ) / ((u₁ : ℚ) - 1)) * ((u₂ : ℚ) / ((u₂ : ℚ) - 1)))) := by
      rw [hH4]
      norm_num
    have hUU : (8 : ℚ) / 7
        < ((u₁ : ℚ) / ((u₁ : ℚ) - 1)) * ((u₂ : ℚ) / ((u₂ : ℚ) - 1)) := by
      have h := hH2
      rw [hH7] at h
      linarith
    have hf1pos : 0 < (u₁ : ℚ) / ((u₁ : ℚ) - 1) := prime_ratio_pos (by omega)
    have hmono : (u₂ : ℚ) / ((u₂ : ℚ) - 1) ≤ (u₁ : ℚ) / ((u₁ : ℚ) - 1) := by
      have h1 : (1 : ℚ) < (u₁ : ℚ) := by exact_mod_cast (by omega : 1 < u₁)
      have hsr : (u₁ : ℚ) ≤ (u₂ : ℚ) := by exact_mod_cast hult.le
      rw [div_le_div_iff₀ (sub_pos.mpr (h1.trans_le hsr)) (sub_pos.mpr h1)]
      linarith
    have hsqU : (8 : ℚ) / 7 < ((u₁ : ℚ) / ((u₁ : ℚ) - 1)) ^ 2 := by
      have hle : ((u₁ : ℚ) / ((u₁ : ℚ) - 1)) * ((u₂ : ℚ) / ((u₂ : ℚ) - 1))
          ≤ ((u₁ : ℚ) / ((u₁ : ℚ) - 1)) ^ 2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left hmono hf1pos.le
      exact lt_of_lt_of_le hUU hle
    have hu₁lt17 : u₁ < 17 := by
      by_contra hcon
      have hge : 17 ≤ u₁ := Nat.le_of_not_lt hcon
      have hle : (u₁ : ℚ) / ((u₁ : ℚ) - 1) ≤ 17 / 16 := by
        have hs : (1 : ℚ) < 17 := by norm_num
        have hsr : (17 : ℚ) ≤ (u₁ : ℚ) := by exact_mod_cast hge
        have h : (u₁ : ℚ) / ((u₁ : ℚ) - 1) ≤ (17 : ℚ) / ((17 : ℚ) - 1) := by
          rw [div_le_div_iff₀ (sub_pos.mpr (hs.trans_le hsr)) (sub_pos.mpr hs)]
          linarith
        simpa only [show (17 : ℚ) - 1 = 16 by norm_num] using h
      have hsq2 : ((u₁ : ℚ) / ((u₁ : ℚ) - 1)) ^ 2 ≤ (17 / 16 : ℚ) ^ 2 :=
        pow_le_pow_left₀ hf1pos.le hle 2
      norm_num at hsq2
      linarith [hsqU, hsq2]
    have hu₁gt7 : 7 < u₁ := lt_of_le_of_ne hq₁u₁ (Ne.symm hu₁neq)
    have hu₁mem : u₁ = 11 ∨ u₁ = 13 := by
      interval_cases u₁
      · exact absurd hu₁odd (by decide)
      · exact absurd hu₁prime (by decide)
      · exact absurd hu₁odd (by decide)
      · decide
      · exact absurd hu₁odd (by decide)
      · decide
      · exact absurd hu₁odd (by decide)
      · exact absurd hu₁prime (by decide)
      · exact absurd hu₁odd (by decide)
    rcases hu₁mem with rfl | rfl
    · have hRC : ∏ q ∈ n.primeFactors, q = 231 * u₂ := by
        rw [hRform]
        ring
      have hPC : ∏ p ∈ n.primeFactors, (p - 1) = 120 * (u₂ - 1) := by
        rw [hPform]
        norm_num
        ring
      have hdiff : ∏ q ∈ n.primeFactors, q - 2 * ∏ p ∈ n.primeFactors, (p - 1)
          = 240 - 9 * u₂ := by
        omega
      have h5 : 5 ≤ ∏ q ∈ n.primeFactors, q
          - 2 * ∏ p ∈ n.primeFactors, (p - 1) := by
        by_contra hlt
        omega
      exact puchta_gives_goal n hn hk h3mem h3min hH2 hH3 hR10 h5
    · have hRC : ∏ q ∈ n.primeFactors, q = 273 * u₂ := by
        rw [hRform]
        ring
      have hPC : ∏ p ∈ n.primeFactors, (p - 1) = 144 * (u₂ - 1) := by
        rw [hPform]
        norm_num
        ring
      have hdiff : ∏ q ∈ n.primeFactors, q - 2 * ∏ p ∈ n.primeFactors, (p - 1)
          = 288 - 15 * u₂ := by
        omega
      have hub : u₂ ≤ 19 := by omega
      interval_cases u₂
      · exact absurd hu₂odd (by decide)
      · exact absurd hu₂prime (by decide)
      · exact absurd hu₂odd (by decide)
      · have h5 : 5 ≤ ∏ q ∈ n.primeFactors, q
            - 2 * ∏ p ∈ n.primeFactors, (p - 1) := by
          omega
        exact puchta_gives_goal n hn hk h3mem h3min hH2 hH3 hR10 h5
      · exact absurd hu₂odd (by decide)
      · have hS : n.primeFactors = {3, 7, 13, 19} := by
          have e1 := Finset.insert_erase h3mem
          have e2 := Finset.insert_erase hq₁T
          rw [← e1, ← e2, hU]
        exact case_primeFactors_371319 n hn hS

/-- **Small component for odd primitive non-deficient numbers with three or four prime factors.**
Let $n$ be an odd primitive non-deficient number with exactly $3$ or exactly $4$ distinct prime
factors, and let $R$ be the product of the distinct prime factors of $n$. Then some prime factor
$p$ of $n$ satisfies $p^{a+1} < 2R$, where $a$ is the exponent of $p$ in $n$.

Source: Joshua Zelinsky, "Must a Primitive Non-Deficient Number
Always Have a Small Component?", Lemma
(label `Checkforexactly3or4distinctprimefactors`). -/
public theorem exists_pow_factorization_add_one_lt_two_mul_radical
    (n : ℕ) (hno : Odd n) (hn : IsPrimitiveNondeficient n)
    (hk : n.primeFactors.card = 3 ∨ n.primeFactors.card = 4) :
    ∃ p ∈ n.primeFactors,
      p ^ (n.factorization p + 1) < 2 * ∏ q ∈ n.primeFactors, q
    := by
  rcases hk with hk | hk
  · exact exists_small_three n hno hn hk
  · exact exists_small_four n hno hn hk

end MathlibExt.NumberTheory.PrimitiveNondeficientWanted
