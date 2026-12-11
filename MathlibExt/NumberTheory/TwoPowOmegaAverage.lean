/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.Bounds
import MathlibExt.NumberTheory.PrimeCounting.AverageOmegaHFree
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# The average number of squarefree divisors

## References

* L. Tóth, *On a class of arithmetic convolutions involving arbitrary sets of integers*,
  Theorem 4.2, <https://arxiv.org/pdf/math/0610581>.
-/

namespace MetaMathlibExt
open Finset Real Filter Asymptotics ArithmeticFunction

private noncomputable def sf : ArithmeticFunction ℝ :=
  ⟨fun n => if Squarefree n then 1 else 0, by simp⟩

private lemma sf_divisors {n : ℕ} (hn : n ≠ 0) :
    (2 : ℝ)^n.primeFactors.card = ((zeta : ArithmeticFunction ℝ) * sf) n := by
  rw [coe_zeta_mul_apply]
  change _ = ∑ d ∈ n.divisors, if Squarefree d then (1 : ℝ) else 0
  rw [← sum_filter, Nat.sum_divisors_filter_squarefree hn]
  simp [UniqueFactorizationMonoid.primeFactors_eq_natPrimeFactors]

private lemma sf_count {y : ℝ} (hy : 0 ≤ y) :
    |(∑ n ∈ Ioc 0 ⌊y⌋₊, sf n) - 6/π^2*y| ≤ 4*√y := by
  have h := PowerFreeParity.abs_card_hfree_sub_le 2 (by decide) y hy
  have he : (Icc 1 ⌊y⌋₊).filter (fun n => ∀ p ∈ n.primeFactors, n.factorization p < 2) =
      (Ioc 0 ⌊y⌋₊).filter Squarefree := by
    ext n
    simp only [mem_filter, mem_Icc, mem_Ioc]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [Nat.squarefree_iff_factorization_le_one hn]
    refine ⟨fun ⟨⟨ha,hb⟩,hp⟩ => ⟨⟨ha,hb⟩, fun p => ?_⟩,
      fun ⟨⟨ha,hb⟩,hp⟩ => ⟨⟨ha,hb⟩, fun p _ => Nat.lt_succ_of_le (hp p)⟩⟩
    by_cases hpn : p ∈ n.primeFactors
    · exact Nat.le_of_lt_succ (hp p hpn)
    · rw [← n.support_factorization, Finsupp.notMem_support_iff] at hpn; omega
  rw [he, Nat.cast_ofNat, riemannZeta_two, Complex.div_ofNat_re, ← Complex.ofReal_pow,
    Complex.ofReal_re] at h
  change |(∑ n ∈ Ioc 0 ⌊y⌋₊, if Squarefree n then (1 : ℝ) else 0) - _| ≤ _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  convert h using 2; ring

private lemma reciprocal_sqrt_sum (N : ℕ) :
    (∑ d ∈ Ioc 0 N, (√(d : ℝ))⁻¹) ≤ 2*√N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) by ext d; simp; omega,
      sum_insert (by simp)]
    have h1 : 0 < √((n+1 : ℕ) : ℝ) := by positivity
    have h2 : √(n : ℝ) ≤ √((n+1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
    have h3 : (√((n+1 : ℕ) : ℝ)-√(n : ℝ))*(√((n+1 : ℕ) : ℝ)+√(n : ℝ)) = 1 := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg (n+1)),
        Nat.cast_succ (R := ℝ) n]
    have hd : (√((n+1 : ℕ) : ℝ))⁻¹ ≤ 2*(√((n+1 : ℕ) : ℝ)-√(n : ℝ)) := by
      rw [inv_eq_one_div, div_le_iff₀ h1]
      nlinarith [sq_nonneg (√((n+1 : ℕ) : ℝ)-√(n : ℝ))]
    linarith

/-- **Average order of $2^{\omega(n)}$.** If $\omega(n)$ counts the distinct prime factors of
$n$, then $\sum_{n\le N}2^{\omega(n)}=(6/\pi^2)N\log N+O(N)$ as $N\to\infty$.

Source: L. Tóth, *On a class of arithmetic convolutions involving arbitrary sets of integers*, §1,
p. 1, and Theorem 4.2, equation (4.2), p. 8, <https://arxiv.org/pdf/math/0610581>. Take $S=\{1\}$:
$\tau_S$ counts the unitary divisors, of which $n$ has $2^{\omega(n)}$. Since $\zeta_S(2)=1$, the
leading coefficient is $1/\zeta(2)=6/\pi^2$. The $O(N)$ form here absorbs the linear secondary
term and the smaller remainder. -/
public theorem sum_twoPowOmega_error_isBigO :
    (fun N : ℕ => (∑ n ∈ Ioc 0 N, (2 : ℝ) ^ n.primeFactors.card) -
      (6 / π ^ 2) * N * log N) =O[atTop] (fun N : ℕ => (N : ℝ)) := by
  let c := 6 / π^2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  apply isBigO_iff.mpr
  refine ⟨8+c, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hdecomp : (∑ n ∈ Ioc 0 N, (2 : ℝ)^n.primeFactors.card) =
      ∑ d ∈ Ioc 0 N, ∑ a ∈ Ioc 0 (N/d), sf a := by
    rw [sum_congr rfl (fun n hn => sf_divisors (mem_Ioc.mp hn).1.ne'), sum_Ioc_mul_eq_sum_sum]
    apply sum_congr rfl; intro d hd; simp [natCoe_apply, (mem_Ioc.mp hd).1.ne']
  have hmain : (∑ d ∈ Ioc 0 N, c*((N : ℝ)/d)) = c*N*(harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum, show Ioc 0 N = Icc 1 N by rfl]
    simp only [Rat.cast_inv, Rat.cast_natCast]; apply sum_congr rfl; intro d _; ring
  have herr : |(∑ d ∈ Ioc 0 N, ∑ a ∈ Ioc 0 (N/d), sf a)-c*N*(harmonic N : ℝ)| ≤ 8*N := by
    rw [← hmain, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ d ∈ Ioc 0 N, 4*√((N : ℝ)/d) := by
        apply sum_le_sum; intro d _
        simpa only [Nat.floor_div_natCast, Nat.floor_natCast, c] using
          sf_count (y := (N : ℝ)/d) (by positivity)
      _ = (4*√N)*∑ d ∈ Ioc 0 N, (√(d : ℝ))⁻¹ := by
        simp_rw [Real.sqrt_div (Nat.cast_nonneg N), div_eq_mul_inv, ← mul_assoc, mul_sum]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (reciprocal_sqrt_sum N) (by positivity : 0 ≤ 4*√N)
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg N)]
  have hh₁ := log_le_harmonic_floor (N : ℝ) (Nat.cast_nonneg N)
  rw [Nat.floor_natCast] at hh₁
  have hh₂ := harmonic_le_one_add_log N
  have hdiff : |c*N*((harmonic N : ℝ)-log N)| ≤ c*N := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c*(N : ℝ))]
    exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨by linarith, by linarith⟩)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), hdecomp]
  change |_ - c*N*log N| ≤ _
  calc
    _ ≤ |(∑ d ∈ Ioc 0 N, ∑ a ∈ Ioc 0 (N/d), sf a)-c*N*(harmonic N : ℝ)| +
        |c*N*((harmonic N : ℝ)-log N)| := by rw [mul_sub]; exact abs_sub_le ..
    _ ≤ _ := by linarith

end MetaMathlibExt
