/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Elementary tools for sums of multiplicative functions

This file collects elementary facts used to estimate sums of multiplicative functions in
J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), arXiv:1311.4600, Section 6.

* `sum_divisors_prod_pow`: a finite Euler product. For a multiplicative function `f` and a finite
  set `P` of primes, the sum of `f` over the divisors of `∏ p ∈ P, p ^ k` is
  `∏ p ∈ P, ∑ i ≤ k, f (p ^ i)`.
* Telescoping bounds for `∑ 1 / (n (n - 1))` and `∑ log n / (n (n - 1))`.
* `prod_one_add_le_exp_sum_of_nonneg_on` and `one_sub_sum_le_prod_one_sub`, the standard
  comparisons between products and sums.
* The product formulas for `φ M / M` and the bound `∏ p ∣ M, (1 + 1 / p) ≤ M / φ M`.
-/

@[expose] public section

open Finset ArithmeticFunction

namespace MathlibExt.NumberTheory.MaynardSieve

/-- **Finite Euler product over divisors.** For a multiplicative arithmetic function `f`, a finite
set `P` of primes and `k : ℕ`, the sum of `f` over the divisors of `∏ p ∈ P, p ^ k` equals
`∏ p ∈ P, ∑ i ∈ range (k + 1), f (p ^ i)`. -/
theorem sum_divisors_prod_pow {R : Type*} [CommSemiring R] {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k : ℕ) :
    ∑ d ∈ (∏ p ∈ P, p ^ k).divisors, f d = ∏ p ∈ P, ∑ i ∈ range (k + 1), f (p ^ i) := by
  rw [← coe_mul_zeta_apply,
    (hf.mul isMultiplicative_zeta.natCast).map_prod (fun p ↦ p ^ k) P ?_]
  · refine prod_congr rfl fun p hp ↦ ?_
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow (hP p hp)]
  · intro p hp q hq hpq
    exact Nat.coprime_pow_primes _ _ (hP p hp) (hP q hq) hpq

/-- A natural number `d ≠ 0` whose prime factors lie in a set `P` of primes and whose prime
exponents are at most `k` divides `∏ p ∈ P, p ^ k`. -/
theorem dvd_prod_pow_of_factorization_le {d k : ℕ} {P : Finset ℕ} (hd : d ≠ 0)
    (hsub : d.primeFactors ⊆ P) (hk : ∀ p, d.factorization p ≤ k) :
    d ∣ ∏ p ∈ P, p ^ k := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hd]
  rw [Finsupp.prod, Nat.support_factorization]
  exact (prod_dvd_prod_of_dvd _ _ fun p _ ↦ pow_dvd_pow p (hk p)).trans
    (prod_dvd_prod_of_subset _ _ _ hsub)

/-- A squarefree natural number whose prime factors lie in `P` divides `∏ p ∈ P, p`. -/
theorem dvd_prod_of_squarefree {d : ℕ} {P : Finset ℕ} (hd : Squarefree d)
    (hsub : d.primeFactors ⊆ P) : d ∣ ∏ p ∈ P, p := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
  exact prod_dvd_prod_of_subset _ _ _ hsub

/-- The divisors of `∏ q ∈ P, q ^ k` that are not divisible by a prime `p ∈ P` are exactly the
divisors of `∏ q ∈ P.erase p, q ^ k`. -/
theorem filter_not_dvd_divisors_prod_pow {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {p k : ℕ}
    (hp : p ∈ P) :
    (∏ q ∈ P, q ^ k).divisors.filter (fun d ↦ ¬ p ∣ d) = (∏ q ∈ P.erase p, q ^ k).divisors := by
  have hpp := hP p hp
  have hsplit : ∏ q ∈ P, q ^ k = p ^ k * ∏ q ∈ P.erase p, q ^ k :=
    (mul_prod_erase P (fun q ↦ q ^ k) hp).symm
  have hne : ∏ q ∈ P.erase p, q ^ k ≠ 0 :=
    prod_ne_zero_iff.mpr fun q hq ↦ pow_ne_zero _ (hP q (mem_of_mem_erase hq)).ne_zero
  have hndvd : ¬ p ∣ ∏ q ∈ P.erase p, q ^ k := by
    intro h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp h
    have hqq := hP q (mem_of_mem_erase hq)
    have := (Nat.prime_dvd_prime_iff_eq hpp hqq).mp (hpp.dvd_of_dvd_pow hpq)
    exact (ne_of_mem_erase hq) this.symm
  ext d
  simp only [mem_filter, Nat.mem_divisors, hsplit]
  constructor
  · rintro ⟨⟨hd, -⟩, hpd⟩
    refine ⟨?_, hne⟩
    have hcop : Nat.Coprime d (p ^ k) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpd).symm
    exact hcop.dvd_of_dvd_mul_left hd
  · rintro ⟨hd, -⟩
    refine ⟨⟨hd.trans (dvd_mul_left _ _), mul_ne_zero (pow_ne_zero _ hpp.ne_zero) hne⟩, ?_⟩
    exact fun h ↦ hndvd (h.trans hd)

/-- Telescoping: `∑_{m < n ≤ K} 1 / (n (n - 1)) = 1 / m - 1 / K` for `1 ≤ m ≤ K`. -/
private theorem sum_Ioc_one_div_mul_pred_eq {m K : ℕ} (hm : 1 ≤ m) (hmK : m ≤ K) :
    ∑ n ∈ Ioc m K, (1 : ℝ) / (n * (n - 1)) = 1 / m - 1 / K := by
  induction K, hmK using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    rw [sum_Ioc_succ_top hK, ih]
    have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    push_cast
    rw [show ((K : ℝ) + 1 - 1) = K by ring]
    field_simp
    ring

/-- `∑_{m < n ≤ K} 1 / (n (n - 1)) ≤ 1 / m` for `1 ≤ m`. -/
theorem sum_Ioc_one_div_mul_pred_le {m : ℕ} (hm : 1 ≤ m) (K : ℕ) :
    ∑ n ∈ Ioc m K, (1 : ℝ) / (n * (n - 1)) ≤ 1 / m := by
  rcases le_total m K with hmK | hKm
  · rw [sum_Ioc_one_div_mul_pred_eq hm hmK]
    have : (0 : ℝ) ≤ 1 / K := by positivity
    linarith
  · rw [Ioc_eq_empty_of_le hKm, sum_empty]
    positivity

private theorem sum_Icc_log_div_mul_pred_le_aux {K : ℕ} (hK : 1 ≤ K) :
    ∑ n ∈ Icc 2 K, Real.log n / (n * (n - 1)) ≤ 2 - (2 + Real.log K) / K := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ K hK ih =>
    rw [show (2 : ℕ) = 1 + 1 from rfl, sum_Icc_succ_top (by omega)]
    rw [show (1 + 1 : ℕ) = 2 from rfl] at ⊢
    refine (add_le_add_left ih _).trans ?_
    have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hlog : Real.log ((K : ℝ) + 1) - Real.log K ≤ 1 / K := by
      have h := Real.log_le_sub_one_of_pos (show 0 < ((K : ℝ) + 1) / K by positivity)
      rw [Real.log_div (by positivity) hK0.ne'] at h
      calc _ ≤ ((K : ℝ) + 1) / K - 1 := h
        _ = 1 / K := by field_simp; ring
    have hmul : ((K : ℝ) + 1) * (Real.log ((K : ℝ) + 1) - Real.log K) ≤ 2 := by
      calc _ ≤ ((K : ℝ) + 1) * (1 / K) := mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = 1 + 1 / K := by field_simp
        _ ≤ 2 := by
          have : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one hK0]; exact hK1
          linarith
    push_cast
    rw [show ((K : ℝ) + 1 - 1) = K by ring]
    have key : (2 + Real.log K) / K - (2 + Real.log ((K : ℝ) + 1)) / ((K : ℝ) + 1) -
        Real.log ((K : ℝ) + 1) / (((K : ℝ) + 1) * K) =
        (2 - ((K : ℝ) + 1) * (Real.log ((K : ℝ) + 1) - Real.log K)) / (K * ((K : ℝ) + 1)) := by
      field_simp
      ring
    have : 0 ≤ (2 - ((K : ℝ) + 1) * (Real.log ((K : ℝ) + 1) - Real.log K)) /
        (K * ((K : ℝ) + 1)) := div_nonneg (by linarith) (by positivity)
    linarith

/-- `∑_{2 ≤ n ≤ K} log n / (n (n - 1)) ≤ 2`. -/
theorem sum_Icc_log_div_mul_pred_le (K : ℕ) :
    ∑ n ∈ Icc 2 K, Real.log n / (n * (n - 1)) ≤ 2 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  refine (sum_Icc_log_div_mul_pred_le_aux hK).trans ?_
  have : 0 ≤ (2 + Real.log K) / K := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ K by exact_mod_cast hK)
    positivity
  linarith

/-- **Product of `1 + aᵢ` against the exponential of the sum.** For a finite set `s` and real
numbers `aᵢ ≥ 0` for `i ∈ s`, $\prod_{i \in s} (1 + a_i) \le \exp(\sum_{i \in s} a_i)$. Unlike
Mathlib's `Real.prod_one_add_le_exp_sum`, nonnegativity is needed only on `s`.

Source: derived here from $1 + x \le e^x$. -/
theorem prod_one_add_le_exp_sum_of_nonneg_on {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∏ i ∈ s, (1 + a i) ≤ Real.exp (∑ i ∈ s, a i) := by
  rw [Real.exp_sum]
  refine prod_le_prod₀ (fun i hi ↦ by linarith [ha i hi]) fun i _ ↦ ?_
  linarith [Real.add_one_le_exp (a i)]

/-- **Weierstrass product inequality.** `1 - ∑ a i ≤ ∏ (1 - a i)` for `0 ≤ a i ≤ 1`. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj, prod_insert hj]
    have ih' := ih fun i hi ↦ ha i (mem_insert_of_mem hi)
    obtain ⟨h0, h1⟩ := ha j (mem_insert_self j s)
    have hprod : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      prod_nonneg fun i hi ↦ by linarith [(ha i (mem_insert_of_mem hi)).2]
    have hprod1 : ∏ i ∈ s, (1 - a i) ≤ 1 :=
      prod_le_one₀ (fun i hi ↦ by linarith [(ha i (mem_insert_of_mem hi)).2])
        fun i hi ↦ by linarith [(ha i (mem_insert_of_mem hi)).1]
    nlinarith

/-- `φ M / M = ∏ p ∣ M, (1 - 1 / p)` for `M ≠ 0`. -/
theorem totient_div_self_eq_prod {M : ℕ} (hM : M ≠ 0) :
    (M.totient : ℝ) / M = ∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ)) := by
  have h := Nat.totient_eq_mul_prod_factors M
  have h' : (M.totient : ℝ) = M * ∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ)) := by
    have := congrArg (fun q : ℚ ↦ (q : ℝ)) h
    simpa [one_div] using this
  rw [h', mul_div_cancel_left₀ _ (by exact_mod_cast hM)]

/-- `0 < φ M / M` for `M ≠ 0`. -/
theorem totient_div_self_pos {M : ℕ} (hM : M ≠ 0) : 0 < (M.totient : ℝ) / M := by
  have := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hM)
  positivity

/-- `φ M / M ≤ 1`. -/
private theorem totient_div_self_le_one (M : ℕ) : (M.totient : ℝ) / M ≤ 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  rw [div_le_one (by exact_mod_cast hM)]
  exact_mod_cast Nat.totient_le M

/-- `1 ≤ M / φ M` for `M ≠ 0`. -/
theorem one_le_self_div_totient {M : ℕ} (hM : M ≠ 0) : 1 ≤ (M : ℝ) / M.totient := by
  have hpos := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hM)
  rw [le_div_iff₀ (by exact_mod_cast hpos), one_mul]
  exact_mod_cast Nat.totient_le M

/-- `∏ p ∣ M, (1 + 1 / p) ≤ M / φ M` for `M ≠ 0`. -/
theorem prod_one_add_inv_le_self_div_totient {M : ℕ} (hM : M ≠ 0) :
    ∏ p ∈ M.primeFactors, (1 + 1 / (p : ℝ)) ≤ (M : ℝ) / M.totient := by
  have hpos := totient_div_self_pos hM
  rw [show (M : ℝ) / M.totient = 1 / ((M.totient : ℝ) / M) by field_simp,
    le_div_iff₀ hpos, totient_div_self_eq_prod hM, ← prod_mul_distrib]
  refine prod_le_one₀ (fun p hp ↦ ?_) fun p hp ↦ ?_
  · have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have : 0 ≤ 1 / (p : ℝ) := by positivity
    nlinarith
  · have : 0 ≤ 1 / (p : ℝ) := by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity
    nlinarith

/-- For `d ≠ 0`, `log d = ∑_{p ∣ d} v_p(d) log p`. -/
private theorem log_natCast_eq_sum_factorization {d : ℕ} (hd : d ≠ 0) :
    Real.log d = ∑ p ∈ d.primeFactors, (d.factorization p : ℝ) * Real.log p := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hd]
  rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Real.log_prod]
  · refine sum_congr rfl fun p _ ↦ ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

/-- If every prime exponent of `d ≠ 0` is at most `k`, then `log d ≤ k ∑_{p ∣ d} log p`. -/
theorem log_natCast_le_mul_sum_log {d k : ℕ} (hd : d ≠ 0) (hk : ∀ p, d.factorization p ≤ k) :
    Real.log d ≤ k * ∑ p ∈ d.primeFactors, Real.log p := by
  rw [log_natCast_eq_sum_factorization hd, mul_sum]
  refine sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hk p) ?_
  exact Real.log_natCast_nonneg p

end MathlibExt.NumberTheory.MaynardSieve
