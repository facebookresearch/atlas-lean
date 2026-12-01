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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternating sums of reciprocal generalized binomial coefficients

For a natural number `n` and complex parameters `u`, `v` with real parts greater than `-1`,
express each reciprocal binomial coefficient as a beta integral. The alternating binomial
sum adds a factor `(1 - t) ^ n` to the integrand, so only one beta integral remains.

## References

* Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related Sums*,
  INTEGERS 26 (2026), Article A19, pp. 1–24, Theorem 16 (p. 18), Theorem 12,
  Equation (42) (p. 15), and the beta-integral identity, Equation (30) (p. 10).
  https://math.colgate.edu/~integers/aa19/aa19.pdf
-/

namespace MetaMathlibExt

open Finset MeasureTheory

/-- **Alternating sum of reciprocal generalized binomial coefficients.** For every natural
number $n$ and all complex numbers $u, v$ with $\operatorname{Re} u > -1$ and
$\operatorname{Re} v > -1$,

$$
\sum_{k=0}^{n} (-1)^k \binom{n}{k} \binom{k+u+v+1}{u+1}^{-1}
= \frac{u+1}{v+1} \binom{n+u+v+1}{v+1}^{-1},
$$

where $\binom{n}{k}$ is the ordinary binomial coefficient and otherwise
$\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex numbers $a, b$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 16 (`integers-2026-A19-thm-16`). -/
public theorem sum_neg_one_pow_choose_inv_gammaBinom (n : ℕ) (u v : ℂ)
    (hu : -1 < u.re) (hv : -1 < v.re) :
    ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : ℂ) * (gammaBinom (k + u + v + 1) (u + 1))⁻¹ =
      (u + 1) / (v + 1) * (gammaBinom (n + u + v + 1) (v + 1))⁻¹ := by
  have hu' : 0 < (u + 1).re := by simpa only [Complex.add_re, Complex.one_re] using
    (show 0 < u.re + 1 by linarith)
  have hv' : 0 < (v + 1).re := by simpa only [Complex.add_re, Complex.one_re] using
    (show 0 < v.re + 1 by linarith)
  have hkv (k : ℕ) : 0 < ((k : ℂ) + v + 1).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hnu : 0 < ((n : ℂ) + u + 1).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  -- The same conversion applies to the summands and to the final reciprocal.
  have hrecip (x y : ℂ) (hx : 0 < (x + 1).re) (hy : 0 < (y + 1).re) :
      (gammaBinom (x + y + 1) (y + 1))⁻¹ = (y + 1) * Complex.betaIntegral (x + 1) (y + 1) := by
    have hy₀ : y + 1 ≠ 0 := fun h => by simp [h] at hy
    rw [gammaBinom, inv_div, show x + y + 1 + 1 = (x + 1) + (y + 1) by ring,
      show x + y + 1 - (y + 1) + 1 = x + 1 by ring,
      Complex.Gamma_add_one (y + 1) hy₀, Complex.betaIntegral_eq_Gamma_mul_div _ _ hx hy]
    ring
  let c (k : ℕ) : ℂ := (-1) ^ k * (n.choose k : ℂ)
  let f (k : ℕ) (t : ℝ) : ℂ := ((t : ℂ) ^ ((k : ℂ) + v)) * (1 - (t : ℂ)) ^ u
  have hf (k : ℕ) : IntervalIntegrable (f k) volume 0 1 := by
    simpa only [f, add_sub_cancel_right] using Complex.betaIntegral_convergent (hkv k) hu'
  have hbin (z : ℂ) : (∑ k ∈ range (n + 1), c k * z ^ k) = (1 - z) ^ n := by
    rw [sub_eq_add_neg, add_comm 1, add_pow]
    refine sum_congr rfl fun k _ => ?_
    simp only [c, one_pow, mul_one, neg_eq_neg_one_mul z, mul_pow]
    ring
  have hsum : (∑ k ∈ range (n + 1), c k * Complex.betaIntegral ((k : ℂ) + v + 1) (u + 1)) =
      Complex.betaIntegral (v + 1) ((n : ℂ) + u + 1) := by
    calc
      _ = ∑ k ∈ range (n + 1), ∫ t : ℝ in 0..1, c k * f k t := by
        refine sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_const_mul]
        simp only [Complex.betaIntegral, f, add_sub_cancel_right]
      _ = ∫ t : ℝ in 0..1, ∑ k ∈ range (n + 1), c k * f k t := by
        symm
        exact intervalIntegral.integral_finsetSum fun k _ => (hf k).const_mul (c k)
      _ = _ := by
        rw [Complex.betaIntegral]
        simp only [add_sub_cancel_right]
        refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht => ?_
        have ht₀ : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
        have ht₁ : (1 : ℂ) - (t : ℂ) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast ht.2.ne')
        calc
          _ = (∑ k ∈ range (n + 1), c k * (t : ℂ) ^ k) *
              ((t : ℂ) ^ v * (1 - (t : ℂ)) ^ u) := by
            rw [sum_mul]
            refine sum_congr rfl fun k _ => ?_
            simp only [f, Complex.cpow_add _ _ ht₀, Complex.cpow_natCast]
            ring
          _ = _ := by
            rw [hbin, Complex.cpow_add _ _ ht₁, Complex.cpow_natCast]
            ring
  calc
    _ = (u + 1) * ∑ k ∈ range (n + 1), c k * Complex.betaIntegral ((k : ℂ) + v + 1) (u + 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have h := hrecip ((k : ℂ) + v) u (hkv k) hu'
      rw [show (k : ℂ) + v + u + 1 = k + u + v + 1 by ring] at h
      rw [h]
      simp only [c]
      ring
    _ = _ := by
      rw [hsum, Complex.betaIntegral_symm ((n : ℂ) + u + 1) (v + 1), hrecip _ _ hnu hv']
      have hv₀ : v + 1 ≠ 0 := fun h => by simp [h] at hv'
      field_simp [hv₀]

end MetaMathlibExt
