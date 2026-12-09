/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuples
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring
import all MathlibExt.NumberTheory.ArithmeticFunction.EulerProductMeanValue
import all MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesCoprimalityDensityEqTsumMoebiusConv

/-!
# Prime-power Euler product for the coprimality density

At each prime, expand the coprimality indicator by inclusion–exclusion over the edges.
The resulting sum over exponent tuples splits into geometric series in each coordinate.
The factor `(1 - 1 / p) ^ k` cancels their common denominators, leaving the finite
edge-subset formula for the local factor.

## References

* László Tóth, *On the Asymptotic Density of k-tuples of Positive Integers with Pairwise
  Non-Coprime Components*, Journal of Integer Sequences 27 (2024), Article 24.8.5,
  Theorem 9, equation (20), p. 10.
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Toth/toth27.pdf
-/

open Finset

namespace MetaMathlibExt

open CoprimalityDensityMoebiusConv

-- Reuse the product formula for absolutely summable complex series over exponent tuples.
private theorem tsum_prod_of_nonneg {k : ℕ} (a : Fin k → ℕ → ℝ)
    (ha : ∀ i n, 0 ≤ a i n) (hs : ∀ i, Summable (a i)) :
    Summable (fun ν : Fin k → ℕ => ∏ i, a i (ν i)) ∧
      (∑' ν : Fin k → ℕ, ∏ i, a i (ν i)) = ∏ i, ∑' n, a i n := by
  have hC := emv_tsum_pi_prod (fun i n => (a i n : ℂ)) fun i =>
    (hs i).congr fun n => by rw [Complex.norm_real, Real.norm_of_nonneg (ha i n)]
  have hcast (ν : Fin k → ℕ) : ((∏ i, a i (ν i) : ℝ) : ℂ) =
      ∏ i, (a i (ν i) : ℂ) := map_prod Complex.ofRealHom _ _
  refine ⟨hC.1.congr (fun ν => ?_), ?_⟩
  · rw [← hcast, Complex.norm_real, Real.norm_of_nonneg (prod_nonneg fun i _ => ha i (ν i))]
  · have hcastSum : ((∏ i, ∑' n, a i n : ℝ) : ℂ) =
        ∏ i, ∑' n, (a i n : ℂ) := by
      calc
        _ = ∏ i, ((∑' n, a i n : ℝ) : ℂ) := map_prod Complex.ofRealHom _ _
        _ = _ := prod_congr rfl fun i _ => Complex.ofReal_tsum (a i)
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum, hcastSum]
    exact (tsum_congr hcast).trans hC.2

-- The local geometric-series argument does not need the index and orientation hypotheses.
set_option linter.unusedVariables false in
/-- **Prime-power Euler product for the coprimality density.** Let $k \ge 2$, let $E$ be a set of
pairs $(a, b)$ with $1 \le a < b \le k$, let $G$ be the graph on $\{1, \dots, k\}$ with edge set
$E$, and let $A_G$ be its coprimality density. For natural numbers $n_1, \dots, n_k$ let
$\delta_G(n_1, \dots, n_k)$ be $1$ if $\gcd(n_a, n_b) = 1$ for every $(a, b) \in E$, and $0$
otherwise. Then
$$A_G = \prod_p \left(1 - \frac{1}{p}\right)^k \sum_{\nu \in \mathbb{N}^k}
\frac{\delta_G(p^{\nu_1}, \dots, p^{\nu_k})}{p^{\nu_1 + \dots + \nu_k}},$$
the product running over all primes $p$ and the sum over all $k$-tuples $\nu$ of natural numbers
(zero allowed).

Source: László Tóth, *On the Asymptotic Density of k-tuples of Positive
Integers with Pairwise Non-Coprime Components*, Journal of Integer Sequences 27
(2024), Article 24.8.5, Theorem 9 (`jis-2024-24.8.5-thm-9`). -/
public theorem coprimalityDensity_eq_prime_power_product {k : ℕ} (hk : 2 ≤ k)
    (E : Finset (Fin k × Fin k)) (hE : ∀ e ∈ E, e.1 < e.2) :
    coprimalityDensity E =
      ∏' p : Nat.Primes, (1 - 1 / ((p : ℕ) : ℝ)) ^ k *
        ∑' ν : Fin k → ℕ, (coprimalityIndicator E (fun i => (p : ℕ) ^ ν i) : ℝ) /
          ((p : ℕ) : ℝ) ^ (∑ i, ν i) := by
  classical
  rw [coprimalityDensity_eq_edge_subset_product]
  refine tprod_congr fun p => ?_
  have hp : (p : ℕ).Prime := p.property
  have hpR : 0 < ((p : ℕ) : ℝ) := by exact_mod_cast hp.pos
  let x : ℝ := 1 / ((p : ℕ) : ℝ)
  have hx : 0 < x := div_pos zero_lt_one hpR
  have hx₁ : x < 1 := (div_lt_iff₀ hpR).2 (by
    rw [one_mul]
    exact_mod_cast hp.one_lt)
  have hxpow (m : ℕ) : x ^ m = 1 / ((p : ℕ) : ℝ) ^ m := by
    simp only [x, one_div_pow]
  let a (F : Finset (Fin k × Fin k)) (i : Fin k) (n : ℕ) : ℝ :=
    if i ∈ vset F ∧ n = 0 then 0 else x ^ n
  have ha (F) (i) (n) : 0 ≤ a F i n := by
    by_cases h : i ∈ vset F ∧ n = 0 <;> simp [a, h, pow_nonneg hx.le]
  have hsa (F) (i) : Summable (a F i) := by
    refine Summable.of_nonneg_of_le (ha F i) (fun n => ?_)
      (summable_geometric_of_lt_one hx.le hx₁)
    by_cases h : i ∈ vset F ∧ n = 0 <;> simp [a, h, pow_nonneg hx.le]
  have hgeo (F) (i) : (∑' n, a F i n) =
      (if i ∈ vset F then x else 1) * (1 / (1 - x)) := by
    by_cases hi : i ∈ vset F
    · have hz : a F i 0 = 0 := by simp [a, hi]
      have htail : (∑' n : ℕ, a F i (n + 1)) = x * (1 / (1 - x)) := by
        calc
          _ = ∑' n : ℕ, x * x ^ n := tsum_congr fun n => by simp [a, pow_succ']
          _ = _ := by simp only [tsum_mul_left, tsum_geometric_of_lt_one hx.le hx₁, one_div]
      rw [if_pos hi, ← htail, ← (hsa F i).sum_add_tsum_nat_add 1, sum_range_one, hz, zero_add]
    · simp only [a, hi, false_and, ↓reduceIte, one_mul, tsum_geometric_of_lt_one hx.le hx₁, one_div]
  have htup (F) := tsum_prod_of_nonneg (a F) (ha F) (hsa F)
  have heval (F) : (∑' ν : Fin k → ℕ, ∏ i, a F i (ν i)) =
      x ^ (vset F).card * (1 / (1 - x)) ^ k := by
    rw [(htup F).2]
    simp only [hgeo, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, card_univ,
      Fintype.card_fin]
  have hpoint (ν : Fin k → ℕ) :
      (coprimalityIndicator E (fun i => (p : ℕ) ^ ν i) : ℝ) /
          ((p : ℕ) : ℝ) ^ (∑ i, ν i) =
        ∑ F ∈ E.powerset, (-1 : ℝ) ^ F.card * ∏ i, a F i (ν i) := by
    have hdvd (i : Fin k) : (p : ℕ) ∣ (p : ℕ) ^ ν i ↔ ν i ≠ 0 := by
      by_cases h : ν i = 0
      · simp [h, hp.not_dvd_one]
      · exact iff_of_true (dvd_pow_self _ h) h
    have hδ : (coprimalityIndicator E (fun i => (p : ℕ) ^ ν i) : ℝ) =
        ∑ F ∈ E.powerset, (-1 : ℝ) ^ F.card *
          ∏ i, (if i ∈ vset F then (if ν i ≠ 0 then 1 else 0) else 1) := by
      rw [← ite_forall_edges_eq_sum E (fun i => ν i ≠ 0)]
      unfold coprimalityIndicator
      push_cast
      congr 1
      apply propext
      exact forall₂_congr fun e _ => by
        simpa only [hdvd] using
          (coprime_iff_of_prime_pow hp ⟨ν e.1, rfl⟩ ⟨ν e.2, rfl⟩)
    have hweight : (∏ i, x ^ ν i) = 1 / ((p : ℕ) : ℝ) ^ (∑ i, ν i) := by
      rw [prod_pow_eq_pow_sum, hxpow]
    rw [hδ, sum_div]
    refine sum_congr rfl fun F _ => ?_
    calc
      _ = (-1 : ℝ) ^ F.card *
          ((∏ i, (if i ∈ vset F then (if ν i ≠ 0 then 1 else 0) else 1 : ℝ)) *
            ∏ i, x ^ ν i) := by rw [hweight]; ring
      _ = _ := by
        rw [← prod_mul_distrib]
        apply congrArg ((-1 : ℝ) ^ F.card * ·)
        exact prod_congr rfl fun i _ => by
          by_cases hi : i ∈ vset F <;> by_cases hn : ν i = 0 <;> simp [a, hi, hn]
  have hcancel : (1 - x) ^ k * (1 / (1 - x)) ^ k = 1 := by
    rw [← mul_pow, one_div, mul_inv_cancel₀ (sub_ne_zero.mpr hx₁.ne'), one_pow]
  change (∑ F ∈ E.powerset, (-1 : ℝ) ^ F.card / ((p : ℕ) : ℝ) ^ (vset F).card) =
    (1 - x) ^ k * ∑' ν : Fin k → ℕ,
      (coprimalityIndicator E (fun i => (p : ℕ) ^ ν i) : ℝ) /
        ((p : ℕ) : ℝ) ^ (∑ i, ν i)
  symm
  rw [tsum_congr hpoint, Summable.tsum_finsetSum
    (fun F _ => (htup F).1.mul_left ((-1 : ℝ) ^ F.card)), mul_sum]
  refine sum_congr rfl fun F _ => ?_
  rw [tsum_mul_left, heval]
  calc
    _ = ((-1 : ℝ) ^ F.card * x ^ (vset F).card) * ((1 - x) ^ k * (1 / (1 - x)) ^ k) := by ring
    _ = _ := by rw [hcancel, mul_one, hxpow, mul_one_div]

end MetaMathlibExt
