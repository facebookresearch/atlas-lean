/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.HalfAngleBetaIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A two-parameter gamma-binomial transform of a polynomial identity

For a polynomial identity with natural exponents in the bases `1 + t` and `t`, use
`t = -sin²(x/2)` and integrate against `cos(x/2)^u * sin(x/2)^v`. When `-1 < u.re` and
`-1 < v.re`, the mixed half-angle integral gives the resulting two-parameter identity.

## References

* Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related Sums*,
  INTEGERS 26 (2026), Article A19, pp. 1–24, Theorem 10, equation (35) (p. 12), using
  Lemma 1, equation (10) (p. 4).
-/

open Complex Finset MeasureTheory Set

namespace MetaMathlibExt

private theorem gammaBinom_complement (a b : ℂ) : gammaBinom a (a - b) = gammaBinom a b := by
  simp only [gammaBinom, sub_sub_cancel, mul_comm (Gamma (a - b + 1)) (Gamma (b + 1))]

private theorem gammaBinom_ne_zero_of_re {a b : ℂ}
    (ha : -1 < a.re) (hb : -1 < b.re) (hab : -1 < (a - b).re) : gammaBinom a b ≠ 0 := by
  have gamma_ne (z : ℂ) (hz : -1 < z.re) : Gamma (z + 1) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith)
  exact div_ne_zero (gamma_ne a ha) (mul_ne_zero (gamma_ne b hb) (gamma_ne (a - b) hab))

-- In the convergent range the evaluated integral is nonzero. The totalized interval integral
-- would vanish if the integrand were not integrable.
private theorem halfAngle_moment_integrable (a b : ℂ) (ha : -1 < a.re) (hb : -1 < b.re) :
    IntervalIntegrable (fun x : ℝ => (Real.cos (x / 2) : ℂ) ^ a * (Real.sin (x / 2) : ℂ) ^ b)
      volume 0 Real.pi := by
  by_contra h
  have hz := intervalIntegral.integral_undef h
  rw [integral_cos_half_cpow_mul_sin_half_cpow a b ha hb] at hz
  have hba : gammaBinom a (a / 2) ≠ 0 := gammaBinom_ne_zero_of_re ha
    (by rw [div_ofNat_re]; linarith)
    (by rw [sub_re, div_ofNat_re]; linarith)
  have hbb : gammaBinom b (b / 2) ≠ 0 := gammaBinom_ne_zero_of_re hb
    (by rw [div_ofNat_re]; linarith)
    (by rw [sub_re, div_ofNat_re]; linarith)
  have hab : gammaBinom ((a + b) / 2) (a / 2) ≠ 0 := gammaBinom_ne_zero_of_re
    (by rw [div_ofNat_re, add_re]; linarith)
    (by rw [div_ofNat_re]; linarith)
    (by rw [sub_re, div_ofNat_re, div_ofNat_re, add_re]; linarith)
  have htwo : (2 : ℂ) ^ (-a - b) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero htwo hpi) hba) hbb)
    (inv_ne_zero hab)) hz

/-- **Two-parameter generalized-binomial sums from a polynomial identity.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\,\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex numbers $u$ and $w$. Let $s, n, m, r$ be natural numbers, let
$f, g \colon \mathbb{N} \to \mathbb{C}$ and $p, q \colon \mathbb{N} \to \mathbb{N}$ satisfy
$$\sum_{k=s}^{n} f(k)\,(1+t)^{p(k)} = \sum_{k=m}^{r} g(k)\, t^{q(k)}
\quad \text{for all } t \in \mathbb{C},$$
and let $u, v$ be complex numbers with $\operatorname{Re} u > -1$ and $\operatorname{Re} v > -1$.
Then
$$\sum_{k=s}^{n} \frac{f(k)}{2^{2p(k)}} \binom{v}{v/2} \binom{2p(k)+u}{(2p(k)+u)/2}
\binom{(2p(k)+u+v)/2}{v/2}^{-1}
= \sum_{k=m}^{r} \frac{(-1)^{q(k)} g(k)}{2^{2q(k)}} \binom{u}{u/2}
\binom{2q(k)+v}{(2q(k)+v)/2} \binom{(2q(k)+u+v)/2}{u/2}^{-1}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 10 (`integers-2026-A19-thm-10`). -/
public theorem sum_two_param_gammaBinom_of_binomial_poly_identity (s n m r : ℕ)
    (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (u v : ℂ) (hu : -1 < u.re) (hv : -1 < v.re) :
    ∑ k ∈ Icc s n,
        f k / 2 ^ (2 * p k) * gammaBinom v (v / 2) *
          gammaBinom (2 * p k + u) ((2 * p k + u) / 2) *
          (gammaBinom ((2 * p k + u + v) / 2) (v / 2))⁻¹ =
      ∑ k ∈ Icc m r,
        (-1) ^ q k * g k / 2 ^ (2 * q k) * gammaBinom u (u / 2) *
          gammaBinom (2 * q k + v) ((2 * q k + v) / 2) *
          (gammaBinom ((2 * q k + u + v) / 2) (u / 2))⁻¹ := by
  let C (x : ℝ) : ℂ := Real.cos (x / 2)
  let S (x : ℝ) : ℂ := Real.sin (x / 2)
  let L (k : ℕ) (x : ℝ) := f k * (C x ^ (2 * p k + u) * S x ^ v)
  let R (k : ℕ) (x : ℝ) := (-1 : ℂ) ^ q k * g k * (C x ^ u * S x ^ (2 * q k + v))
  let c : ℂ := (2 : ℂ) ^ (-u - v) * Real.pi
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  have hc : c ≠ 0 := mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl htwo))
    (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have scale (j : ℕ) :
      (2 : ℂ) ^ (-u - v - ((2 * j : ℕ) : ℂ)) * Real.pi = c / (2 : ℂ) ^ (2 * j) := by
    rw [cpow_sub _ _ htwo, cpow_natCast]
    dsimp only [c]
    ring
  have hshift (z : ℂ) (hz : -1 < z.re) (j : ℕ) : -1 < (2 * (j : ℂ) + z).re := by
    norm_num [add_re, mul_re]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hL (k : ℕ) : IntervalIntegrable (L k) volume 0 Real.pi :=
    (halfAngle_moment_integrable _ _ (hshift u hu (p k)) hv).const_mul _
  have hR (k : ℕ) : IntervalIntegrable (R k) volume 0 Real.pi :=
    (halfAngle_moment_integrable _ _ hu (hshift v hv (q k))).const_mul _
  have hpoint : EqOn (fun x => ∑ k ∈ Icc s n, L k x) (fun x => ∑ k ∈ Icc m r, R k x)
      (Ioo 0 Real.pi) := by
    intro x hx
    have hx₀ := hx.1
    have hxπ := hx.2
    have hS : S x ≠ 0 := ofReal_ne_zero.mpr
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
    have hC : C x ≠ 0 := ofReal_ne_zero.mpr
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
    have hsq : 1 + -(S x ^ 2) = C x ^ 2 := by
      dsimp only [S, C]
      exact_mod_cast (show 1 + -(Real.sin (x / 2) ^ 2) = Real.cos (x / 2) ^ 2 by
        linarith [Real.sin_sq_add_cos_sq (x / 2)])
    let weight := C x ^ u * S x ^ v
    have h := congrArg (fun y : ℂ => weight * y) (hP (-(S x ^ 2)))
    change weight * (∑ k ∈ Icc s n, _) = weight * (∑ k ∈ Icc m r, _) at h
    rw [Finset.mul_sum, Finset.mul_sum] at h
    calc
      (∑ k ∈ Icc s n, L k x) = ∑ k ∈ Icc s n, weight * (f k * (1 + -(S x ^ 2)) ^ p k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [L, weight]
        rw [hsq, cpow_add _ _ hC, show 2 * (p k : ℂ) = ((2 * p k : ℕ) : ℂ) by push_cast; rfl,
          cpow_natCast, ← pow_mul]
        ring
      _ = ∑ k ∈ Icc m r, weight * (g k * (-(S x ^ 2)) ^ q k) := h
      _ = ∑ k ∈ Icc m r, R k x := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [R, weight]
        rw [cpow_add _ _ hS, show 2 * (q k : ℂ) = ((2 * q k : ℕ) : ℂ) by push_cast; rfl,
          cpow_natCast, ← neg_one_mul (S x ^ (2 : ℕ)), mul_pow, pow_mul (S x) 2 (q k)]
        ring
  have hLeval (k : ℕ) :
      (∫ x in (0 : ℝ)..Real.pi, L k x) = c *
        (f k / 2 ^ (2 * p k) * gammaBinom v (v / 2) *
          gammaBinom (2 * p k + u) ((2 * p k + u) / 2) *
          (gammaBinom ((2 * p k + u + v) / 2) (v / 2))⁻¹) := by
    dsimp only [L, C, S]
    rw [intervalIntegral.integral_const_mul,
      integral_cos_half_cpow_mul_sin_half_cpow _ _ (hshift u hu (p k)) hv,
      show -(2 * (p k : ℂ) + u) - v = -u - v - ((2 * p k : ℕ) : ℂ) by push_cast; ring,
      scale]
    rw [← gammaBinom_complement ((2 * p k + u + v) / 2) ((2 * p k + u) / 2),
      show (2 * (p k : ℂ) + u + v) / 2 - (2 * p k + u) / 2 = v / 2 by ring]
    ring
  have hReval (k : ℕ) :
      (∫ x in (0 : ℝ)..Real.pi, R k x) = c *
        ((-1) ^ q k * g k / 2 ^ (2 * q k) * gammaBinom u (u / 2) *
          gammaBinom (2 * q k + v) ((2 * q k + v) / 2) *
          (gammaBinom ((2 * q k + u + v) / 2) (u / 2))⁻¹) := by
    dsimp only [R, C, S]
    rw [intervalIntegral.integral_const_mul,
      integral_cos_half_cpow_mul_sin_half_cpow _ _ hu (hshift v hv (q k)),
      show -u - (2 * (q k : ℂ) + v) = -u - v - ((2 * q k : ℕ) : ℂ) by push_cast; ring,
      scale, show (u + (2 * (q k : ℂ) + v)) / 2 = (2 * q k + u + v) / 2 by ring]
    ring
  have hI := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) Real.pi_pos.le hpoint
  rw [intervalIntegral.integral_finsetSum (fun k _ => hL k),
    intervalIntegral.integral_finsetSum (fun k _ => hR k)] at hI
  simp only [hLeval, hReval, ← Finset.mul_sum] at hI
  exact mul_left_cancel₀ hc hI

end MetaMathlibExt
