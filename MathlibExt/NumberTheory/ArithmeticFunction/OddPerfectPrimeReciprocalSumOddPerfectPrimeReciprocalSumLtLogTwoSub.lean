/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.EulerPrime
import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectPrimeReciprocalSumPrimitiveNondeficientPrimeReciprocalSumLtOfSingleOddExponent

/-!
# Zelinsky's upper bound on the prime reciprocal sum of an odd perfect number

If $n$ is an odd perfect number with least prime factor $p_1 \ge 11$, then the sum of the
reciprocals of its distinct prime factors is less than $\log 2 - 11/(50p_1^2)$.

## References

* Joshua Zelinsky, *The Sum of the Reciprocals of the Prime Divisors of an Odd Perfect or Odd
  Primitive Non-deficient Number*, INTEGERS 25 (2025), Article A59 (arXiv:2402.14234v5),
  Corollary 1.
-/

open MathlibExt.NumberTheory.PrimitiveNondeficientWanted

namespace MetaMathlibExt

private theorem succ_dvd_sigma_prime_pow (q a : ℕ) (hq : q.Prime) (ha : Odd a) :
    q + 1 ∣ (ArithmeticFunction.sigma 1) (q ^ a) := by
  obtain ⟨t, rfl⟩ := ha
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]
  induction t with
  | zero =>
    change q + 1 ∣ ∑ i ∈ Finset.range 2, q ^ i
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      pow_one]
    exact ⟨1, by ring⟩
  | succ t ih =>
    have hN : 2 * (t + 1) + 1 + 1 = (2 * t + 1 + 1) + 2 := by ring
    rw [hN, Finset.sum_range_succ, Finset.sum_range_succ]
    have hpair : q + 1 ∣ q ^ (2 * t + 1 + 1) + q ^ (2 * t + 1 + 1 + 1) := by
      have hfac : q ^ (2 * t + 1 + 1) + q ^ (2 * t + 1 + 1 + 1) =
          (q + 1) * q ^ (2 * t + 1 + 1) := by
        have hpow : q ^ (2 * t + 1 + 1 + 1) = q ^ (2 * t + 1 + 1) * q := pow_succ _ _
        rw [hpow]
        ring
      exact ⟨q ^ (2 * t + 1 + 1), hfac⟩
    have hadd : q + 1 ∣ (∑ i ∈ Finset.range (2 * t + 1 + 1), q ^ i) +
        (q ^ (2 * t + 1 + 1) + q ^ (2 * t + 1 + 1 + 1)) := ih.add hpair
    have hassoc : (∑ i ∈ Finset.range (2 * t + 1 + 1), q ^ i) + q ^ (2 * t + 1 + 1) +
        q ^ (2 * t + 1 + 1 + 1) =
        (∑ i ∈ Finset.range (2 * t + 1 + 1), q ^ i) +
        (q ^ (2 * t + 1 + 1) + q ^ (2 * t + 1 + 1 + 1)) := by ring
    rwa [hassoc]

private theorem two_minFac_le_succ_of_euler (n q a r : ℕ) (hodd : Odd n)
    (hperf : n.Perfect) (hq : q.Prime) (hqmem : q ∈ n.primeFactors)
    (hn : n = q ^ a * r ^ 2) (ha : Odd a) (hcop : q.Coprime r) :
    2 * n.minFac ≤ q + 1 := by
  have hpos : 0 < n := hperf.2
  have hqodd : Odd q := by
    have hdvd : q ∣ n := Nat.dvd_of_mem_primeFactors hqmem
    rcases hq.eq_two_or_odd with rfl | hmod
    · exact absurd hdvd hodd.not_two_dvd_nat
    · exact Nat.odd_iff.mpr hmod
  have hsig2n : (ArithmeticFunction.sigma 1) n = 2 * n := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
  have hcop' : (q ^ a).Coprime (r ^ 2) := hcop.pow a 2
  have hmult : (ArithmeticFunction.sigma 1) (q ^ a * r ^ 2) =
      (ArithmeticFunction.sigma 1) (q ^ a) * (ArithmeticFunction.sigma 1) (r ^ 2) :=
    ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
      ArithmeticFunction.isMultiplicative_sigma hcop'.gcd_eq_one
  rw [← hn] at hmult
  have hdvd1 : (ArithmeticFunction.sigma 1) (q ^ a) ∣ 2 * n := by
    rw [← hsig2n, hmult]
    exact ⟨_, rfl⟩
  have hdvd2 : q + 1 ∣ 2 * n :=
    (succ_dvd_sigma_prime_pow q a hq ha).trans hdvd1
  obtain ⟨t, ht⟩ := hqodd
  have h2 : 2 * (t + 1) ∣ 2 * n := by
    have hq1 : q + 1 = 2 * (t + 1) := by omega
    rw [← hq1]
    exact hdvd2
  have hdvd3 : t + 1 ∣ n := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp h2
  have ht2 : 2 ≤ t + 1 := by
    have h2le := hq.two_le
    have hne : q ≠ 2 := by
      intro h
      omega
    have hq3 : 3 ≤ q := by omega
    omega
  have hle : n.minFac ≤ t + 1 := Nat.minFac_le_of_dvd ht2 hdvd3
  have hq1 : q + 1 = 2 * (t + 1) := by omega
  omega

private theorem sum_divisors_mul_le (m t : ℕ) (hm0 : m ≠ 0) (ht2 : 2 ≤ t) :
    t * (∑ d ∈ Nat.divisors m, d) + 1 ≤ ∑ d ∈ Nat.divisors (m * t), d := by
  have ht0 : t ≠ 0 := by omega
  have hmt0 : m * t ≠ 0 := mul_ne_zero hm0 ht0
  set s : Finset ℕ := Finset.image (fun d => d * t) (Nat.divisors m) with hs
  have hnotin : (1 : ℕ) ∉ s := by
    intro h
    simp only [hs, Finset.mem_image] at h
    obtain ⟨d, hd, hdt⟩ := h
    have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hm0 (zero_dvd_iff.mp hdvd)
    have hd1 : 1 ≤ d := by omega
    have h2le : (1 : ℕ) * 2 ≤ d * t := Nat.mul_le_mul hd1 ht2
    omega
  have hinj : ∀ a ∈ Nat.divisors m, ∀ b ∈ Nat.divisors m, a * t = b * t → a = b := by
    intro a _ b _ hab
    exact mul_right_cancel₀ ht0 hab
  have hsum_img : ∑ d ∈ s, d = t * (∑ d ∈ Nat.divisors m, d) := by
    rw [hs, Finset.sum_image hinj, ← Finset.sum_mul, mul_comm]
  have hsub : s ∪ {1} ⊆ Nat.divisors (m * t) := by
    intro x hx
    simp only [hs, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hx
    refine Nat.mem_divisors.mpr ⟨?_, hmt0⟩
    rcases hx with ⟨d, hd, rfl⟩ | rfl
    · exact mul_dvd_mul_right (Nat.mem_divisors.mp hd).1 t
    · exact one_dvd _
  have hdisj : Disjoint s {1} := Finset.disjoint_singleton_right.mpr hnotin
  have hunion : ∑ d ∈ s ∪ {1}, d = t * (∑ d ∈ Nat.divisors m, d) + 1 := by
    rw [Finset.sum_union hdisj, hsum_img, Finset.sum_singleton]
  calc t * (∑ d ∈ Nat.divisors m, d) + 1 = ∑ d ∈ s ∪ {1}, d := hunion.symm
    _ ≤ ∑ d ∈ Nat.divisors (m * t), d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

private theorem perfect_isPrimitiveNondeficient (n : ℕ) (hperf : n.Perfect) :
    IsPrimitiveNondeficient n := by
  have hpos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := ne_of_gt hpos
  have hsum : ∑ d ∈ Nat.divisors n, d = 2 * n :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
  refine ⟨⟨hn0, by omega⟩, fun m hm hlt => ?_⟩
  have hmdvd : m ∣ n := (Nat.mem_divisors.mp hm).1
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hn0 (zero_dvd_iff.mp hmdvd)
  obtain ⟨t, ht⟩ := hmdvd
  have ht2 : 2 ≤ t := by
    rcases lt_or_ge t 2 with h | h
    · have h01 : t = 0 ∨ t = 1 := by omega
      rcases h01 with rfl | rfl
      · simp only [mul_zero] at ht
        exact absurd ht hn0
      · rw [mul_one] at ht
        omega
    · exact h
  have hle := sum_divisors_mul_le m t hm0 ht2
  rw [← ht, hsum] at hle
  by_contra hcon
  have hge : 2 * m ≤ ∑ d ∈ Nat.divisors m, d := not_lt.mp hcon
  have hmul : t * (2 * m) ≤ t * (∑ d ∈ Nat.divisors m, d) :=
    Nat.mul_le_mul le_rfl hge
  have hnt : 2 * n = t * (2 * m) := by
    rw [ht]
    ring
  omega

private theorem exists_euler_prime_factor (n : ℕ) (hodd : Odd n) (hperf : n.Perfect) :
    ∃ q, q ∈ n.primeFactors ∧ Odd (n.factorization q) ∧
      (∀ p ∈ n.primeFactors, p ≠ q → Even (n.factorization p)) ∧
      2 * n.minFac ≤ q + 2 := by
  obtain ⟨q, s, m, hqprime, hn_eq, _hqmod, hsmod, hcop⟩ :=
    euler_odd_perfect_form n hodd hperf
  have hs4 : s % 4 = 1 := hsmod
  have hsodd : Odd s := ⟨2 * (s / 4), by
    have h4 := hs4
    clear hn_eq _hqmod hcop hqprime hsmod hodd hperf
    omega⟩
  have hsne : s ≠ 0 := by
    have h4 := hs4
    clear hn_eq _hqmod hcop hqprime hsmod hodd hperf hsodd
    omega
  have hn0 : n ≠ 0 := hperf.2.ne'
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hsne
  have hqdvd : q ∣ n := ⟨q ^ t * m ^ 2, by rw [hn_eq, pow_succ', mul_assoc]⟩
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqprime, hqdvd, hn0⟩
  have hq0 : q ≠ 0 := hqprime.pos.ne'
  have hm0 : m ≠ 0 := by
    intro h
    have hn0' : n = 0 := by simpa [h] using hn_eq
    exact hn0 hn0'
  have hpow1 : q ^ (t + 1) ≠ 0 := pow_ne_zero _ hq0
  have hpow2 : m ^ 2 ≠ 0 := pow_ne_zero _ hm0
  have hqnm : ¬ q ∣ m := hqprime.coprime_iff_not_dvd.mp hcop
  have hfact_q : n.factorization q = t + 1 := by
    have h1 : (q ^ (t + 1)).factorization q = t + 1 :=
      Nat.factorization_pow_self hqprime
    have hm0' : m.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqnm
    have h2 : (m ^ 2).factorization q = 0 := by
      simp [Nat.factorization_pow, Finsupp.smul_apply, hm0']
    rw [hn_eq, Nat.factorization_mul hpow1 hpow2, Finsupp.add_apply, h1, h2,
      add_zero]
  have hqodd : Odd (n.factorization q) := by
    rw [hfact_q]
    exact hsodd
  have heven : ∀ p ∈ n.primeFactors, p ≠ q → Even (n.factorization p) := by
    intro p hpm hpq
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hpdvd : ¬ p ∣ q ^ (t + 1) := by
      intro h
      have h2 : p ∣ q := hpprime.dvd_of_dvd_pow h
      have h3 : p = q := (Nat.prime_dvd_prime_iff_eq hpprime hqprime).mp h2
      exact hpq h3
    have h1 : (q ^ (t + 1)).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hpdvd
    have h2 : (m ^ 2).factorization p = 2 * (m.factorization p) := by
      simp [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    rw [hn_eq, Nat.factorization_mul hpow1 hpow2, Finsupp.add_apply, h1, h2,
      zero_add]
    exact ⟨m.factorization p, by omega⟩
  have h2m := two_minFac_le_succ_of_euler n q (t + 1) m hodd hperf hqprime hqmem
    hn_eq hsodd hcop
  exact ⟨q, hqmem, hqodd, heven, by omega⟩

/-- **Zelinsky's upper bound on the prime reciprocal sum of an odd perfect number.** Let $n$ be an
odd perfect number whose least prime factor $p_1$ satisfies $p_1 \ge 11$, and let
$T(n) = \sum_{p \mid n} 1/p$, the sum over the primes $p$ dividing $n$. Then
$T(n) < \log 2 - \frac{11}{50 p_1^2}$. The least-prime-factor bound already implies oddness:
if $n$ were even, its least prime factor would be $2$.

Source: Joshua Zelinsky, *The Sum of the Reciprocals of the Prime Divisors of an Odd
Perfect or Odd Primitive Non-deficient Number*, INTEGERS 25 (2025), Article A59,
Corollary 1 (`integers-2025-A59-cor-1`). -/
public theorem oddPerfect_primeReciprocalSum_lt_log_two_sub
    (n : ℕ) (hperf : n.Perfect) (h11 : 11 ≤ n.minFac) :
    ∑ p ∈ n.primeFactors, (1 : ℝ) / p < Real.log 2 - 11 / (50 * (n.minFac : ℝ) ^ 2) := by
  have hodd : Odd n := Nat.not_even_iff_odd.mp fun heven => by
    have hle := Nat.minFac_le_of_dvd (by decide : 2 ≤ (2 : ℕ)) heven.two_dvd
    omega
  obtain ⟨q, hqmem, hqodd, heven, h2m⟩ := exists_euler_prime_factor n hodd hperf
  have hprim := perfect_isPrimitiveNondeficient n hperf
  exact primitiveNondeficient_primeReciprocalSum_lt_of_single_odd_exponent n q hprim
    hqmem hqodd heven h11 h2m

end MetaMathlibExt
