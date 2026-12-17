/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic

/-!
# Comparison of the Euler totient and the sum of divisors

## References

* P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=127),
  April 2018 draft, Proposition 9.9, p. 127.
-/

open Finset Filter
open scoped Topology

namespace Nat

private noncomputable abbrev eulerFactor (p : ℕ) : ℝ := (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹
private noncomputable abbrev ratio (n : ℕ) : ℝ :=
  (ArithmeticFunction.sigma 1 n : ℝ) * n.totient / (n : ℝ) ^ 2

private theorem eulerFactor_gt {p : ℕ} (hp : p.Prime) : 1 < eulerFactor p := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h' : (1 : ℝ) < p ^ 2 := by nlinarith
  apply (one_lt_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ h'))).mpr
  linarith [inv_pos.mpr (sq_pos_of_pos (by linarith : (0 : ℝ) < p))]

private theorem partial_limit : Tendsto (fun n : ℕ ↦ ∏ p ∈ n.primesBelow, eulerFactor p)
    atTop (𝓝 (Real.pi ^ 2 / 6)) := by
  apply Filter.tendsto_ofReal_iff.mp
  have H := riemannZeta_eulerProduct (s := 2) (by norm_num)
  rw [riemannZeta_two] at H
  simpa [eulerFactor, Complex.cpow_neg] using H

-- Extend the finite product by a prime not dividing n before comparing with ζ(2).
-- This supplies strictness independently of the multiplicities in n.
private theorem partial_strict (n : ℕ) :
    (∏ p ∈ n.primeFactors, eulerFactor p) < Real.pi ^ 2 / 6 := by
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (n + 1)
  have hnot : q ∉ n.primeFactors := fun h ↦ by
    have := Nat.le_of_mem_primeFactors h; omega
  have he : 0 < ∏ p ∈ n.primeFactors, eulerFactor p := prod_pos fun p hp ↦
    lt_trans zero_lt_one (eulerFactor_gt (Nat.prime_of_mem_primeFactors hp))
  have hh : (∏ p ∈ insert q n.primeFactors, eulerFactor p) ≤ Real.pi ^ 2 / 6 := by
    apply ge_of_tendsto partial_limit
    filter_upwards [eventually_gt_atTop q] with j hj
    apply prod_le_prod_of_subset_of_one_le₀
    · intro p hp; rcases mem_insert.mp hp with rfl | hp
      · exact Nat.mem_primesBelow.mpr ⟨hj, hprime⟩
      · exact Nat.mem_primesBelow.mpr ⟨by have := Nat.le_of_mem_primeFactors hp; omega,
          Nat.prime_of_mem_primeFactors hp⟩
    · intro p hp; rcases mem_insert.mp hp with rfl | hp
      · exact (lt_trans zero_lt_one (eulerFactor_gt hprime)).le
      · exact (lt_trans zero_lt_one (eulerFactor_gt (Nat.prime_of_mem_primeFactors hp))).le
    · exact fun p hp _ ↦ (eulerFactor_gt (Nat.mem_primesBelow.mp hp).2).le
  rw [prod_insert hnot] at hh
  exact lt_of_lt_of_le (lt_mul_of_one_lt_left he (eulerFactor_gt hprime)) hh

private theorem ratio_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ratio (p ^ (j + 1)) = 1 - ((p : ℝ) ^ (j + 2))⁻¹ := by
  have hp₀ : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold ratio
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.totient_prime_pow_succ hp]
  push_cast [Nat.cast_sub hp.one_le]
  calc _ = (∑ i ∈ range (j + 2), (p : ℝ) ^ i) * (p - 1) / p ^ (j + 2) := by
             rw [pow_succ (p : ℝ) (j + 1), pow_succ (p : ℝ) j]; field_simp
       _ = _ := by rw [geom_sum_mul]; field_simp

/-- **Sigma–totient comparison.** For every $n>1$, the ratio $\sigma(n)\varphi(n)/n^2$ is
strictly between $6/\pi^2$ and $1$.

Source: P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=127),
April 2018 draft, Proposition 9.9, p. 127. The strict bounds are printed for all $n$; the
upper bound is an equality at $n=1$. The stated lower bound uses $1/\zeta(2)=6/\pi^2$. -/
public theorem sigma_mul_totient_ratio_bounds {n : ℕ} (hn : 1 < n) :
    6 / Real.pi ^ 2 < (ArithmeticFunction.sigma 1 n : ℝ) * n.totient / (n : ℝ) ^ 2 ∧
      (ArithmeticFunction.sigma 1 n : ℝ) * n.totient / (n : ℝ) ^ 2 < 1 := by
  have hm (x y : ℕ) (h : x.Coprime y) : ratio (x * y) = ratio x * ratio y := by
    simp only [ratio, Nat.totient_mul h,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h,
      Nat.cast_mul, mul_pow]; ring
  have fact := Nat.multiplicative_factorization ratio hm (by simp [ratio]) (by omega : n ≠ 0)
  rw [Nat.prod_factorization_eq_prod_primeFactors] at fact
  change 6 / Real.pi ^ 2 < ratio n ∧ ratio n < 1
  rw [fact]
  have loc (p : ℕ) (hp : p ∈ n.primeFactors) :
      (eulerFactor p)⁻¹ ≤ ratio (p ^ n.factorization p) ∧ ratio (p ^ n.factorization p) < 1 := by
    have H := Nat.prime_of_mem_primeFactors hp
    have he : n.factorization p ≠ 0 := by rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero he
    rw [hj, ratio_pow H]; dsimp [eulerFactor]; rw [inv_inv]
    have h₁ : (1 : ℝ) ≤ p := by exact_mod_cast H.one_le
    have hpos : (0 : ℝ) < p := by positivity
    constructor
    · apply sub_le_sub_left; apply inv_anti₀ (by positivity)
      exact pow_le_pow_right₀ h₁ (by omega)
    · exact sub_lt_self _ (by positivity)
  have hpos (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < eulerFactor p :=
    lt_trans zero_lt_one (eulerFactor_gt (Nat.prime_of_mem_primeFactors hp))
  constructor
  · calc 6 / Real.pi ^ 2 = (Real.pi ^ 2 / 6)⁻¹ := by rw [inv_div]
         _ < (∏ p ∈ n.primeFactors, eulerFactor p)⁻¹ :=
           (inv_lt_inv₀ (by positivity) (prod_pos hpos)).mpr (partial_strict n)
         _ = ∏ p ∈ n.primeFactors, (eulerFactor p)⁻¹ := (prod_inv_distrib ..).symm
         _ ≤ _ := prod_le_prod₀ (fun p hp ↦ (inv_pos.mpr (hpos p hp)).le) (fun p hp ↦ (loc p hp).1)
  · simpa using prod_lt_prod_of_nonempty₀
      (fun p hp ↦ (inv_pos.mpr (hpos p hp)).trans_le (loc p hp).1)
      (fun p hp ↦ (loc p hp).2) (Nat.nonempty_primeFactors.mpr hn)

end Nat
