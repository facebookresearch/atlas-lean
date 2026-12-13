/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.HalfAngleBetaIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The odd-index identity for generalized central binomial coefficients

Taking the odd part of two binomial expansions isolates the required parities. Multiplying
by a cosine and a sine power and integrating gives a mixed beta integral for each summand.
-/

open Complex Finset MeasureTheory
open Set (EqOn Ioo)

namespace MetaMathlibExt

private lemma odd_binomial_part (a b : ℂ) (m : ℕ) :
    (a + b) ^ m - (a - b) ^ m = 2 * ∑ k ∈ Icc 1 ((m + 1) / 2),
      (m.choose (2*k-1) : ℂ) * a ^ (m - (2*k-1)) * b ^ (2*k-1) := by
  rw [add_comm a b, show a - b = -b + a by ring, add_pow, add_pow, ← sum_sub_distrib]
  calc
    _ = ∑ j ∈ (range (m + 1)).filter Odd, 2 * ((m.choose j : ℂ) * a ^ (m-j) * b ^ j) := by
      rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      rw [← neg_one_mul b, mul_pow]
      by_cases hj : Odd j
      · rw [ite_eq_left hj, hj.neg_one_pow]; ring
      · rw [ite_eq_right hj, (Nat.not_odd_iff_even.mp hj).neg_one_pow]; ring
    _ = _ := by
      rw [mul_sum]; symm
      refine sum_bij (fun k _ => 2*k-1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro k hk
        simp only [mem_Icc] at hk
        simp only [mem_filter, mem_range, Nat.odd_iff]
        omega
      · intro k hk l hl he
        simp only [mem_Icc] at hk hl
        omega
      · intro j hj
        simp only [mem_filter, mem_range, Nat.odd_iff] at hj
        exact ⟨(j+1)/2, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

private lemma double_angle_odd_sum (a b : ℂ) (hab : a ^ 2 + b ^ 2 = 1) (n : ℕ) :
    ∑ k ∈ Icc 1 n, ((2*n).choose (2*k-1) : ℂ) * a^(2*n-(2*k-1)) * b^(2*k-1) =
      ∑ k ∈ Icc 1 ((n+1)/2), (n.choose (2*k-1) : ℂ) * (2*a*b)^(2*k-1) := by
  have hsub := odd_binomial_part a b (2*n)
  have h := odd_binomial_part 1 (2*a*b) n
  rw [pow_mul, pow_mul, show (a+b)^2 = 1 + 2*a*b by linear_combination hab,
    show (a-b)^2 = 1 - 2*a*b by linear_combination hab, h,
    show (2*n+1)/2 = n by omega] at hsub
  simp only [one_pow, mul_one] at hsub
  exact (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hsub).symm

/-- **Odd-index identity for generalized central binomial coefficients.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex $u$, $w$, which for natural $u$, $w$ is the ordinary binomial coefficient.
For every natural number $n$ and every real $v > -1$,
$$
\sum_{k=1}^{n} \binom{2n}{2k-1} \binom{2(n-k+1)}{n-k+1} \binom{2k-1+v}{(2k-1+v)/2}
\binom{(2n+v+1)/2}{n-k+1}^{-1}
= \sum_{k=1}^{\lceil n/2 \rceil} \binom{n}{2k-1} 2^{2n+1-2k} \binom{2k}{k}
\binom{2k-1+v}{(2k-1+v)/2} \binom{(4k+v-1)/2}{k}^{-1}.
$$

This is equation (57) of the source.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 19 (`integers-2026-A19-thm-19`). -/
public theorem sum_choose_two_mul_sub_one_gammaBinom_odd (n : ℕ) (v : ℝ)
    (hv : -1 < v) :
    ∑ k ∈ Icc 1 n,
        ((2 * n).choose (2 * k - 1) : ℂ) * ((2 * (n - k + 1)).choose (n - k + 1) : ℂ) *
          gammaBinom (2 * k - 1 + v) ((2 * k - 1 + v) / 2) *
          (gammaBinom ((2 * n + v + 1) / 2) ((n : ℂ) - k + 1))⁻¹ =
      ∑ k ∈ Icc 1 ((n + 1) / 2),
        (n.choose (2 * k - 1) : ℂ) * 2 ^ (2 * n + 1 - 2 * k) * ((2 * k).choose k : ℂ) *
          gammaBinom (2 * k - 1 + v) ((2 * k - 1 + v) / 2) *
          (gammaBinom ((4 * k + v - 1) / 2) k)⁻¹ := by
  let C (x : ℝ) : ℂ := Real.cos (x / 2)
  let S (x : ℝ) : ℂ := Real.sin (x / 2)
  let a (k : ℕ) : ℂ := 2 * k - 1 + v
  let d (k : ℕ) := 2 * k - 1
  let c : ℂ := (2 : ℂ) ^ (-((2 * n + 1 : ℕ) : ℂ) - v) * Real.pi
  let L (k : ℕ) (x : ℝ) := ((2 * n).choose (d k) : ℂ) *
    (C x ^ (2 * (n - k + 1)) * S x ^ a k)
  let R (k : ℕ) (x : ℝ) := ((n.choose (d k) : ℂ) * 2 ^ d k) * (C x ^ (2 * k) * S x ^ a k)
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  have hc : c ≠ 0 := mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl htwo))
    (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hcast (k : ℕ) (hk : 1 ≤ k) : (d k : ℂ) = 2 * k - 1 := by
    dsimp [d]; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; rfl
  have ha {k : ℕ} (hk : 1 ≤ k) : -1 < (a k).re := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    norm_num [a, add_re, sub_re, mul_re]; linarith
  have hint (j : ℕ) {k : ℕ} (hk : 1 ≤ k) :
      IntervalIntegrable (fun x => C x ^ (2 * j) * S x ^ a k) volume 0 Real.pi := by
    simpa only [C, S, cpow_natCast] using intervalIntegrable_cos_half_cpow_mul_sin_half_cpow
      ((2 * j : ℕ) : ℂ) (a k)
      (by rw [natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) (2 * j)]) (ha hk)
  have hpt : EqOn (fun x => ∑ k ∈ Icc 1 n, L k x)
      (fun x => ∑ k ∈ Icc 1 ((n + 1) / 2), R k x) (Ioo 0 Real.pi) := by
    intro x hx
    have hx₀ := hx.1
    have hxπ := hx.2
    have hS : S x ≠ 0 := ofReal_ne_zero.mpr
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
    have hsq : C x ^ 2 + S x ^ 2 = 1 := by
      dsimp only [C, S]; exact_mod_cast Real.cos_sq_add_sin_sq (x / 2)
    have hs (k : ℕ) (hk : 1 ≤ k) : S x ^ a k = S x ^ d k * S x ^ (v : ℂ) := by
      dsimp only [a]; rw [← hcast k hk, cpow_add _ _ hS, cpow_natCast]
    have h := congrArg (fun z : ℂ => z * (C x * S x ^ (v : ℂ)))
      (double_angle_odd_sum (C x) (S x) hsq n)
    rw [sum_mul, sum_mul] at h
    refine Eq.trans (sum_congr rfl fun k hk => ?_) (h.trans (sum_congr rfl fun k hk => ?_))
    · obtain ⟨hk₁, hkn⟩ := mem_Icc.mp hk
      dsimp only [L]; rw [hs k hk₁]
      rw [show 2 * (n - k + 1) = (2 * n - (2*k-1)) + 1 by omega, pow_succ]
      dsimp only [d]; ring
    · have hk₁ := (mem_Icc.mp hk).1
      have hpow : C x ^ (2 * k) = C x ^ (2 * k - 1) * C x := by
        calc
          _ = C x ^ ((2 * k - 1) + 1) := congrArg (C x ^ ·) (by omega)
          _ = _ := pow_succ _ _
      dsimp only [R]; rw [hs k hk₁, mul_pow, mul_pow, hpow]
      dsimp only [d]; ring
  have hI := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) Real.pi_pos.le hpt
  rw [intervalIntegral.integral_finsetSum
      (fun k hk => (hint (n-k+1) (mem_Icc.mp hk).1).const_mul _),
    intervalIntegral.integral_finsetSum (fun k hk => (hint k (mem_Icc.mp hk).1).const_mul _)] at hI
  have moment (j : ℕ) {k : ℕ} (hk : 1 ≤ k) :
      (∫ x in (0 : ℝ)..Real.pi, C x ^ (2*j) * S x ^ a k) =
        (2 : ℂ) ^ (-((2*j : ℕ) : ℂ) - a k) * Real.pi * ((2*j).choose j : ℂ) *
          gammaBinom (a k) (a k / 2) * (gammaBinom ((((2*j : ℕ) : ℂ) + a k)/2) j)⁻¹ := by
    have h := integral_cos_half_cpow_mul_sin_half_cpow ((2*j : ℕ) : ℂ) (a k)
      (by rw [natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) (2 * j)]) (ha hk)
    rw [show (((2*j : ℕ) : ℂ) / 2) = j by push_cast; ring, gammaBinom_natCast] at h
    simpa only [C,S,cpow_natCast] using h
  have evalL (k) (hk : k ∈ Icc 1 n) : (∫ x in (0 : ℝ)..Real.pi, L k x) =
      c * (((2*n).choose (d k) : ℂ) * ((2*(n-k+1)).choose (n-k+1) : ℂ) * gammaBinom (a k) (a k/2) *
        (gammaBinom ((2*n+v+1)/2) ((n:ℂ)-k+1))⁻¹) := by
    obtain ⟨hk₁,hkn⟩ := mem_Icc.mp hk
    dsimp only [L]; rw [intervalIntegral.integral_const_mul, moment _ hk₁]
    dsimp only [a,c]; push_cast [Nat.cast_sub hkn]; ring_nf
  have evalR (k) (hk : k ∈ Icc 1 ((n+1)/2)) : (∫ x in (0 : ℝ)..Real.pi, R k x) =
      c * ((n.choose (d k) : ℂ) * 2^(2*n+1-2*k) * ((2*k).choose k : ℂ) * gammaBinom (a k) (a k/2) *
        (gammaBinom ((4*k+v-1)/2) k)⁻¹) := by
    obtain ⟨hk₁,hkn⟩ := mem_Icc.mp hk
    have hle : 2*k ≤ 2*n+1 := by omega
    have scale : (2:ℂ) ^ d k * 2 ^ (-((2*k : ℕ) : ℂ) - a k) =
        (2:ℂ) ^ (-((2*n+1 : ℕ) : ℂ) - v) * 2 ^ (2*n+1-2*k) := by
      rw [← cpow_natCast _ (d k), ← cpow_natCast _ (2*n+1-2*k), ← cpow_add _ _ htwo,
        ← cpow_add _ _ htwo, hcast k hk₁]
      congr 1; dsimp only [a]; push_cast [Nat.cast_sub hle]; ring
    dsimp only [R]; rw [intervalIntegral.integral_const_mul, moment _ hk₁,
      show (((2*k : ℕ) : ℂ) + a k) / 2 = (4*k+v-1)/2 by dsimp [a]; push_cast; ring]
    dsimp only [c]
    linear_combination (n.choose (d k) : ℂ) * Real.pi * ((2*k).choose k : ℂ) *
      gammaBinom (a k) (a k/2) * (gammaBinom ((4*k+v-1)/2) k)⁻¹ * scale
  rw [sum_congr rfl evalL, sum_congr rfl evalR, ← mul_sum, ← mul_sum] at hI
  exact mul_left_cancel₀ hc hI

end MetaMathlibExt
