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
import Mathlib.Tactic.Ring

/-!
# The alternating convolution of generalized central binomial coefficients

Expand the difference of the squared half-angle functions by the binomial theorem. Integrating
against a sine power turns each summand into a mixed beta integral; the full-angle cosine
moment vanishes for odd powers and supplies the central coefficient for even powers.
-/

open Complex Finset MeasureTheory Set

namespace MetaMathlibExt

/-- **Alternating convolution of generalized central binomial coefficients.** For every
natural number $n$ and every real $v > -1$, the sum

$$
\sum_{k=0}^{n} (-1)^k \binom{n}{k} \binom{2k+v}{(2k+v)/2} \binom{2n-2k+v}{(2n-2k+v)/2}
\binom{n+v}{(2k+v)/2}^{-1}
$$

equals $2^n \binom{n}{n/2} \binom{v}{v/2} \binom{(n+v)/2}{v/2}^{-1}$ when $n$ is even and $0$
when $n$ is odd. Here $\binom{n}{k}$ and $\binom{n}{n/2}$ are ordinary binomial coefficients and
otherwise $\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex numbers $a, b$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 5 (`integers-2026-A19-thm-5`). -/
public theorem sum_neg_one_pow_choose_gammaBinom_complement (n : ℕ) (v : ℝ)
    (hv : -1 < v) :
    ∑ k ∈ range (n + 1),
        (-1 : ℂ) ^ k * (n.choose k : ℂ) * gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          gammaBinom (2 * n - 2 * k + v) ((2 * n - 2 * k + v) / 2) *
          (gammaBinom (n + v) ((2 * k + v) / 2))⁻¹ =
      if Even n then
        2 ^ n * (n.choose (n / 2) : ℂ) * gammaBinom v (v / 2) *
          (gammaBinom ((n + v) / 2) (v / 2))⁻¹
      else 0 := by
  let C (x : ℝ) : ℂ := Real.cos (x / 2)
  let S (x : ℝ) : ℂ := Real.sin (x / 2)
  let a (k : ℕ) : ℂ := 2 * k + v
  let t (k : ℕ) : ℂ := (-1) ^ k * (n.choose k : ℂ)
  let F (k : ℕ) (x : ℝ) := ((2 : ℂ) ^ (v : ℂ) * t k) * (C x ^ a k * S x ^ a (n - k))
  let c : ℂ := (2 : ℂ) ^ (-2 * (n : ℂ) - v) * Real.pi
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  have hc : c ≠ 0 := mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl htwo))
    (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have ha (k : ℕ) : -1 < (a k).re := by
    norm_num [a, add_re, mul_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hint (k : ℕ) : IntervalIntegrable (F k) volume 0 Real.pi :=
    (intervalIntegrable_cos_half_cpow_mul_sin_half_cpow _ _ (ha k) (ha (n-k))).const_mul _
  have hpt : EqOn (fun x => ∑ k ∈ range (n + 1), F k x)
      (fun x => (-1 : ℂ) ^ n * ((Real.cos x : ℂ) ^ n * (Real.sin x : ℂ) ^ (v : ℂ)))
      (Ioo 0 Real.pi) := by
    intro x hx
    have hx₀ := hx.1
    have hxπ := hx.2
    have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < x / 2 by linarith)
      (show x / 2 < Real.pi by linarith [Real.pi_pos])
    have ht := Real.cos_pos_of_mem_Ioo (show x / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) by
      constructor <;> linarith [Real.pi_pos])
    have weight : (Real.sin x : ℂ) ^ (v : ℂ) =
        (2 : ℂ) ^ (v : ℂ) * S x ^ (v : ℂ) * C x ^ (v : ℂ) := by
      have h := Real.sin_two_mul (x / 2)
      rw [show 2 * (x / 2) = x by ring] at h
      rw [h, ofReal_mul,
        mul_cpow_ofReal_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs.le) ht.le,
        ofReal_mul, mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs.le]
      simp only [ofReal_ofNat, S, C]
    have diff : - (C x ^ 2) + S x ^ 2 = -(Real.cos x : ℂ) := by
      have h := Real.cos_two_mul' (x / 2)
      rw [show 2 * (x / 2) = x by ring] at h
      dsimp only [C,S]; rw [h]; push_cast; ring
    have splitPow (z : ℂ) (hz : z ≠ 0) (k : ℕ) : z ^ a k = (z ^ 2) ^ k * z ^ (v : ℂ) := by
      dsimp only [a]
      rw [cpow_add _ _ hz, show 2 * (k : ℂ) = ((2 * k : ℕ) : ℂ) by push_cast; rfl,
        cpow_natCast, pow_mul]
    calc
      _ = (∑ k ∈ range (n + 1), (-(C x ^ 2)) ^ k * (S x ^ 2) ^ (n-k) * (n.choose k : ℂ)) *
          (Real.sin x : ℂ) ^ (v : ℂ) := by
        rw [sum_mul, weight]; refine sum_congr rfl fun k _ => ?_
        dsimp only [F,t]
        rw [splitPow _ (ofReal_ne_zero.mpr ht.ne'), splitPow _ (ofReal_ne_zero.mpr hs.ne'),
          ← neg_one_mul (C x ^ 2), mul_pow]; ring
      _ = _ := by rw [← add_pow, diff, ← neg_one_mul (Real.cos x : ℂ), mul_pow]; ring
  have hI := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) Real.pi_pos.le hpt
  rw [intervalIntegral.integral_finsetSum (fun k _ => hint k), intervalIntegral.integral_const_mul,
    integral_cos_pow_mul_sin_cpow n (v : ℂ) (by simpa using hv)] at hI
  have hev (k : ℕ) (hk : k ∈ range (n + 1)) : (∫ x in (0 : ℝ)..Real.pi, F k x) =
      c * (t k * gammaBinom (2 * k + v) ((2 * k + v) / 2) *
        gammaBinom (2 * n - 2 * k + v) ((2 * n - 2 * k + v) / 2) *
        (gammaBinom (n + v) ((2 * k + v) / 2))⁻¹) := by
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    have hb : a (n-k) = 2 * n - 2 * k + v := by dsimp [a]; rw [Nat.cast_sub hkn]; ring
    have hab : (a k + a (n-k)) / 2 = n + v := by rw [hb]; dsimp [a]; ring
    have hscale : (2 : ℂ) ^ (v : ℂ) * (2 : ℂ) ^ (-a k - a (n-k)) =
        (2 : ℂ) ^ (-2 * (n : ℂ) - v) := by
      rw [← cpow_add _ _ htwo, hb]; congr 1; dsimp [a]; ring
    dsimp only [F, C, S]
    rw [intervalIntegral.integral_const_mul, integral_cos_half_cpow_mul_sin_half_cpow _ _
      (ha k) (ha (n-k)), hab]
    dsimp only [c]; rw [← hscale, hb]; dsimp only [a]; ring
  rw [sum_congr rfl hev, ← mul_sum] at hI
  apply mul_left_cancel₀ hc
  refine hI.trans ?_
  split_ifs with he
  · obtain ⟨m, rfl⟩ := he
    have hs : (-1 : ℂ) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
    have hm : (m + m : ℂ) / 2 = m := by ring
    have hbin := gammaBinom_natCast (m + m) m
    have hcomp : gammaBinom (((m : ℂ) + m + v) / 2) m =
        gammaBinom (((m : ℂ) + m + v) / 2) ((v : ℂ) / 2) := by
      unfold gammaBinom
      rw [show ((m : ℂ) + m + v) / 2 - m = v / 2 by ring,
        show ((m : ℂ) + m + v) / 2 - v / 2 = m by ring, mul_comm]
    have hsc : (2 : ℂ) ^ (-((m : ℂ) + m) - v) =
        (2 : ℂ) ^ (-2 * ((m : ℂ) + m) - v) * 2 ^ (m + m) := by
      rw [← cpow_natCast, ← cpow_add _ _ htwo]; congr 1; push_cast; ring
    have hn : (m + m) / 2 = m := by omega
    simp only [Nat.cast_add] at hbin
    simp only [hs, one_mul, Nat.cast_add, hm, hn]
    rw [hcomp, hbin, hsc]; dsimp only [c]; push_cast; ring
  · ring

end MetaMathlibExt
