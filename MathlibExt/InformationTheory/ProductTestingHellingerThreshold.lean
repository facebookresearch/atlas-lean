/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.MarkovMixing
public import Mathlib.Analysis.Real.Sqrt
import MathlibExt.Probability.FiniteStatisticalDistance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace InformationTheory

open Finset Real Filter
open scoped Topology
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_eq_sum_abs_sub_div_two)

private lemma affinity_bounds {A : Type*} [Fintype A] (p q : A → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ x, 0 ≤ q x) (h1 : ∑ x, p x = 1) (h2 : ∑ x, q x = 1) :
    let b := ∑ x, √(p x)*√(q x)
    0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ tvDist p q ∧ 1-b ≤ tvDist p q ∧ (tvDist p q)^2 + b^2 ≤ 1 := by
  let b := ∑ x, √(p x)*√(q x)
  have b0 : 0 ≤ b := sum_nonneg fun _ _ => by positivity
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun x => √(p x)) (fun x => √(q x))
  simp only [sq_sqrt (hp _),sq_sqrt (hq _),h1,h2,one_mul] at cs
  change b^2 ≤ 1 at cs
  have lower := MathlibExt.Probability.FiniteStatisticalDistance.sum_min_eq_one_sub_tvDist h1 h2
  have mb : (∑ x, min (p x) (q x)) ≤ b := by
    apply sum_le_sum; intro x _
    rcases le_total (p x) (q x) with h | h
    · rw [min_eq_left h]; calc
        p x = √(p x)*√(p x) := (mul_self_sqrt (hp x)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg _)
    · rw [min_eq_right h]; calc
        q x = √(q x)*√(q x) := (mul_self_sqrt (hq x)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (sqrt_le_sqrt h) (sqrt_nonneg _)
  rw [lower] at mb; refine ⟨b0, by nlinarith, ?_, by linarith, ?_⟩
  · rw [tvDist_eq_sum_abs_sub_div_two]
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  · have hs := sum_mul_sq_le_sq_mul_sq univ (fun x => |√(p x)-√(q x)|) (fun x => √(p x)+√(q x))
    have eq (x) : |√(p x)-√(q x)| * (√(p x)+√(q x)) = |p x-q x| := by
      rw [← abs_of_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (a := √(p x)+√(q x))]
      rw [← abs_mul,sub_mul, mul_add, mul_add]; congr 1
      nlinarith [sq_sqrt (hp x),sq_sqrt (hq x)]
    have es (x) : |√(p x)-√(q x)|^2 = p x + q x - 2*(√(p x)*√(q x)) := by
      rw [sq_abs]; nlinarith [sq_sqrt (hp x), sq_sqrt (hq x)]
    have ep (x) : (√(p x)+√(q x))^2 = p x + q x + 2*(√(p x)*√(q x)) := by
      nlinarith [sq_sqrt (hp x), sq_sqrt (hq x)]
    simp only [eq,es,ep,sum_sub_distrib,sum_add_distrib,← mul_sum,h1,h2] at hs
    rw [tvDist_eq_sum_abs_sub_div_two]; nlinarith

private lemma threshold (v b : ℕ → ℝ) (h0 : ∀ n, 0 ≤ b n) (h1 : ∀ n, b n ≤ 1)
    (v0 : ∀ n, 0 ≤ v n) (hl : ∀ n, 1 - (b n) ^ n ≤ v n)
    (hu : ∀ n, (v n) ^ 2 + ((b n) ^ n) ^ 2 ≤ 1) :
    let s := fun n : ℕ => (n:ℝ)*(1-b n)
    (Tendsto v atTop (𝓝 0) ↔ Tendsto s atTop (𝓝 0)) ∧
    (Tendsto v atTop (𝓝 1) ↔ Tendsto s atTop atTop) := by
  let s := fun n : ℕ => (n:ℝ)*(1-b n)
  change (Tendsto v atTop (𝓝 0) ↔ Tendsto s atTop (𝓝 0)) ∧
    (Tendsto v atTop (𝓝 1) ↔ Tendsto s atTop atTop)
  have s0 (n) : 0 ≤ s n := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (h1 n))
  have be (n : ℕ) : b n ^ n ≤ exp (-s n) := by
    rw [show -s n = ↑n * (-(1-b n)) by dsimp [s]; ring, exp_nat_mul]
    apply pow_le_pow_left₀ (h0 _); simpa using one_sub_le_exp_neg (1-b n)
  have v1 (n) : v n ≤ 1 := by nlinarith [hu n,sq_nonneg (b n ^ n)]
  constructor
  · constructor
    · intro hv
      have he : Tendsto (fun n => exp (-s n)) atTop (𝓝 1) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hv.const_sub 1)
          tendsto_const_nhds (fun n => by linarith [hl n,be n])
          (fun n => exp_le_one_iff.mpr (neg_nonpos.mpr (s0 n)))
      simpa [Function.comp_def] using
        ((continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp he).neg
    · intro hs
      have hv (n) : v n ≤ √(2*s n) := by
        apply le_sqrt_of_sq_le
        have hh := one_add_mul_le_pow (a := b n-1) (by linarith [h0 n]) n
        rw [show 1+(b n-1) = b n by ring] at hh
        have hp : b n^n ≤ 1 := pow_le_one₀ (h0 n) (h1 n)
        have hbp : 1-b n^n ≤ s n := by dsimp [s]; nlinarith
        nlinarith [hu n, sq_nonneg (1-b n^n)]
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ v0 hv
      simpa using (hs.const_mul 2).sqrt
  · constructor
    · intro hv
      have hpow : Tendsto (fun n => b n^n) atTop (𝓝 0) := by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
          (fun n => pow_nonneg (h0 n) n) (fun n => le_sqrt_of_sq_le (by linarith [hu n]) :
            ∀ n, b n^n ≤ √(1-(v n)^2))
        simpa using ((hv.pow 2).const_sub 1).sqrt
      apply tendsto_atTop.2; intro K
      filter_upwards [hpow.eventually_lt_const (exp_pos (-2*K)),
        (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2*K)] with n hn hn'
      by_contra! h
      have half : 1/2 ≤ b n := by
        by_contra! hh; dsimp only [s] at h
        nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (sub_nonneg.mpr hh.le)]
      have pos : 0 < b n := by linarith
      have lb := one_sub_inv_le_log_of_pos pos
      have invb : (b n)⁻¹-1 ≤ 2*(1-b n) := by
        rw [inv_eq_one_div]; field_simp [pos]; nlinarith [mul_nonneg (sub_nonneg.mpr half)
          (sub_nonneg.mpr (h1 n))]
      have e : -2*K ≤ (n:ℝ)*log (b n) := by
        dsimp [s] at h; nlinarith [mul_le_mul_of_nonneg_left
          (show -2*(1-b n) ≤ log (b n) by linarith) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      have h' := exp_le_exp.mpr e; rw [exp_nat_mul, exp_log pos] at h'; linarith
    · intro hs
      have he := tendsto_exp_neg_atTop_nhds_zero.comp hs
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds
        (fun n => by linarith [be n,hl n] : ∀ n, 1-exp (-s n) ≤ v n) v1
      simpa [Function.comp_def] using he.const_sub 1

/-- **The Hellinger threshold for repeated testing.** Take $n$ independent observations from
one of two finite-alphabet laws that may vary with $n$. Their product total variation tends
to zero precisely when $n h_n$ tends to zero, and tends to one precisely when $n h_n$ diverges
to infinity. Here $h_n$ is one minus the single-observation Bhattacharyya coefficient, or half
the unnormalized squared Hellinger distance.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.3, Theorem 7.8 and (7.25), p. 124, finite-alphabet case.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem product_testing_hellinger_threshold {A : Type*} [Fintype A] (p q : ℕ → A → ℝ)
    (hp : ∀ n x, 0 ≤ p n x) (hq : ∀ n x, 0 ≤ q n x) (hp1 : ∀ n, ∑ x, p n x = 1)
    (hq1 : ∀ n, ∑ x, q n x = 1) :
    let V := fun n => tvDist (fun z : Fin n → A => ∏ i, p n (z i)) (fun z => ∏ i, q n (z i))
    let s := fun n : ℕ => (n:ℝ)*(1-∑ x, √(p n x)*√(q n x))
    (Tendsto V atTop (𝓝 0) ↔ Tendsto s atTop (𝓝 0)) ∧
      (Tendsto V atTop (𝓝 1) ↔ Tendsto s atTop atTop) := by
  classical
  let b := fun n => ∑ x, √(p n x)*√(q n x)
  have hb n := affinity_bounds (p n) (q n) (hp n) (hq n) (hp1 n) (hq1 n)
  have prodmass (r : A → ℝ) (hr : ∑ x, r x = 1) (n : ℕ) :
      ∑ z : Fin n → A, (∏ i, r (z i)) = 1 := by rw [← Fintype.sum_pow,hr, one_pow]
  have H (n) := affinity_bounds (fun z : Fin n → A => ∏ i, p n (z i)) (fun z => ∏ i, q n (z i))
    (fun z => prod_nonneg fun i _ => hp _ _) (fun z => prod_nonneg fun i _ => hq _ _)
    (prodmass _ (hp1 n) _) (prodmass _ (hq1 n) _)
  have tensor (n : ℕ) : (∑ z : Fin n → A, √(∏ i, p n (z i))*√(∏ i, q n (z i))) = b n^n := by
    simp_rw [sqrt_prod _ (fun i _ => hp _ _), sqrt_prod _ (fun i _ => hq _ _), ← prod_mul_distrib]
    exact (Fintype.sum_pow (fun x => √(p n x)*√(q n x)) n).symm
  dsimp only at H; simp only [tensor] at H
  exact threshold _ b (fun n => (hb n).1) (fun n => (hb n).2.1) (fun n => (H n).2.2.1)
    (fun n => (H n).2.2.2.1) (fun n => (H n).2.2.2.2)

end InformationTheory
