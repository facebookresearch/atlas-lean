/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.HalfAngleBetaIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Adegoke's two-parameter Simons identity

Apply Simons's polynomial identity to the squared half-angle functions, integrate against
`cos(x/2)^u sin(x/2)^v`, and cancel the common nonzero factor in the beta integral evaluation.
-/

namespace MetaMathlibExt

open Finset MeasureTheory Polynomial Real Set

-- Equation (61) at `-t`, via the reflection of the shifted Legendre polynomial.
private lemma simons_reflection (n : ℕ) (t : ℂ) :
    ∑ k ∈ range (n + 1), (-1) ^ (n - k) * (n.choose k : ℂ) * ((n + k).choose k : ℂ) *
        (1 - t) ^ k =
      ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : ℂ) * ((n + k).choose k : ℂ) * t ^ k := by
  have h := (shiftedLegendre_eval_symm n t).symm
  simp only [shiftedLegendre, map_sum, map_mul, map_pow, aeval_C, aeval_X, algebraMap_int_eq,
    Int.coe_castRingHom, Int.cast_neg, Int.cast_one, Int.cast_natCast,
    Nat.choose_symm_add (a := n), mul_sum] at h
  refine (sum_congr rfl fun k hk ↦ ?_).trans h
  have hs : (-1 : ℂ) ^ n * (-1) ^ k = (-1) ^ (n - k) := by
    have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    calc
      _ = (-1 : ℂ) ^ (n - k + k) * (-1) ^ k := by rw [Nat.sub_add_cancel hkn]
      _ = _ := by rw [pow_add, mul_assoc, ← mul_pow]; simp
  simp only [← mul_assoc, hs]

private noncomputable def halfAngleWeight (a b : ℂ) (x : ℝ) : ℂ :=
  (Real.cos (x / 2) : ℂ) ^ a * (Real.sin (x / 2) : ℂ) ^ b

private lemma gammaBinom_swap (a b : ℂ) : gammaBinom a (a - b) = gammaBinom a b := by
  rw [gammaBinom, gammaBinom, sub_sub_cancel, mul_comm]

private lemma gammaBinom_nonzero {a b : ℂ} (hb : -1 < b.re) (hab : -1 < (a - b).re)
    (ha : -1 < a.re) : gammaBinom a b ≠ 0 := by
  have hGamma (z : ℂ) (hz : -1 < z.re) : Complex.Gamma (z + 1) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    rw [Complex.add_re, Complex.one_re]
    linarith
  exact div_ne_zero (hGamma a ha) (mul_ne_zero (hGamma b hb) (hGamma (a - b) hab))

private lemma halfAngleWeight_integrable (a b : ℂ) (ha : -1 < a.re) (hb : -1 < b.re) :
    IntervalIntegrable (halfAngleWeight a b) volume 0 π := by
  -- On this domain the integral formula is nonzero, so it cannot be the undefined integral.
  by_contra h
  have hi := intervalIntegral.integral_undef h
  have hcentral (z : ℂ) (hz : -1 < z.re) : gammaBinom z (z / 2) ≠ 0 := by
    apply gammaBinom_nonzero _ _ hz
    · rw [Complex.div_ofNat_re]; linarith
    · rw [Complex.sub_re, Complex.div_ofNat_re]; linarith
  have hd : gammaBinom ((a + b) / 2) (a / 2) ≠ 0 := by
    apply gammaBinom_nonzero
    · rw [Complex.div_ofNat_re]; linarith
    · rw [show (a + b) / 2 - a / 2 = b / 2 by ring, Complex.div_ofNat_re]; linarith
    · rw [Complex.div_ofNat_re, Complex.add_re]; linarith
  change (∫ x in (0 : ℝ)..π, (Real.cos (x / 2) : ℂ) ^ a * (Real.sin (x / 2) : ℂ) ^ b) = 0 at hi
  rw [integral_cos_half_cpow_mul_sin_half_cpow a b ha hb] at hi
  have hs : (2 : ℂ) ^ (-a - b) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs (by exact_mod_cast Real.pi_ne_zero))
    (hcentral a ha)) (hcentral b hb)) (inv_ne_zero hd) hi

private lemma shift_re_gt_neg_one (a : ℂ) (ha : -1 < a.re) (k : ℕ) :
    -1 < (2 * (k : ℂ) + a).re := by
  rw [two_mul, Complex.add_re, Complex.add_re, Complex.natCast_re]
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma cpow_two_mul_add (z a : ℂ) (hz : z ≠ 0) (k : ℕ) :
    z ^ (2 * (k : ℂ) + a) = (z ^ (2 : ℕ)) ^ k * z ^ a := by
  rw [mul_comm (2 : ℂ), Complex.cpow_add _ _ hz, Complex.cpow_nat_mul, Complex.cpow_two]

private lemma halfAngle_scale (a b : ℂ) (k : ℕ) :
    (2 : ℂ) ^ (-a - b - (2 : ℂ) * k) = (2 : ℂ) ^ (-a - b) / 2 ^ (2 * k) := by
  rw [← Nat.cast_ofNat (R := ℂ) (n := 2), ← Nat.cast_mul,
    Complex.cpow_sub _ _ (by norm_num), Complex.cpow_natCast]

/-- **Two-parameter Simons-type symmetry.** Let $\binom{a}{b}$ denote the generalized binomial
coefficient $\Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$. For every natural number $n$ and all real
$u > -1$ and $v > -1$,
$$\sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k} 2^{-2k} \binom{n+k}{k} \binom{v}{v/2}
\binom{2k+u}{(2k+u)/2} \binom{(2k+u+v)/2}{v/2}^{-1} = \sum_{k=0}^{n} (-1)^k \binom{n}{k}
2^{-2k} \binom{n+k}{k} \binom{u}{u/2} \binom{2k+v}{(2k+v)/2} \binom{(2k+u+v)/2}{u/2}^{-1}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Proposition 8 (`integers-2026-A19-prop-8`). -/
public theorem simons_two_param_gammaBinom (n : ℕ) (u v : ℝ) (hu : -1 < u)
    (hv : -1 < v) :
    ∑ k ∈ range (n + 1),
        (-1) ^ (n - k) * (n.choose k : ℂ) / 2 ^ (2 * k) * ((n + k).choose k : ℂ) *
          gammaBinom v (v / 2) * gammaBinom (2 * k + u) ((2 * k + u) / 2) *
          (gammaBinom ((2 * k + u + v) / 2) (v / 2))⁻¹ =
      ∑ k ∈ range (n + 1),
        (-1) ^ k * (n.choose k : ℂ) / 2 ^ (2 * k) * ((n + k).choose k : ℂ) *
          gammaBinom u (u / 2) * gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          (gammaBinom ((2 * k + u + v) / 2) (u / 2))⁻¹ := by
  have hu' : -1 < (u : ℂ).re := by simpa only [Complex.ofReal_re] using hu
  have hv' : -1 < (v : ℂ).re := by simpa only [Complex.ofReal_re] using hv
  let a (k : ℕ) : ℂ := 2 * k + u
  let b (k : ℕ) : ℂ := 2 * k + v
  have ha (k : ℕ) : -1 < (a k).re := shift_re_gt_neg_one u hu' k
  have hb (k : ℕ) : -1 < (b k).re := shift_re_gt_neg_one v hv' k
  let l (k : ℕ) : ℂ := (-1) ^ (n - k) * (n.choose k : ℂ) * ((n + k).choose k : ℂ)
  let r (k : ℕ) : ℂ := (-1) ^ k * (n.choose k : ℂ) * ((n + k).choose k : ℂ)
  have hpoint : EqOn
      (fun x ↦ ∑ k ∈ range (n + 1), l k * halfAngleWeight (a k) v x)
      (fun x ↦ ∑ k ∈ range (n + 1), r k * halfAngleWeight u (b k) x) (Ioo 0 π) := by
    intro x hx
    let C : ℂ := Real.cos (x / 2)
    let S : ℂ := Real.sin (x / 2)
    have hC : C ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩).ne'
    have hS : S ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])).ne'
    have hsq : 1 - S ^ 2 = C ^ 2 := by
      dsimp only [S, C]
      exact_mod_cast (show 1 - Real.sin (x / 2) ^ 2 = Real.cos (x / 2) ^ 2 by
        linarith [Real.sin_sq_add_cos_sq (x / 2)])
    have href := simons_reflection n (S ^ 2)
    rw [hsq] at href
    change (∑ k ∈ range (n + 1), l k * (C ^ a k * S ^ (v : ℂ))) =
      ∑ k ∈ range (n + 1), r k * (C ^ (u : ℂ) * S ^ b k)
    simp only [a, b, cpow_two_mul_add _ _ hC, cpow_two_mul_add _ _ hS]
    calc
      _ = (∑ k ∈ range (n + 1), l k * (C ^ 2) ^ k) * (C ^ (u : ℂ) * S ^ (v : ℂ)) := by
        rw [sum_mul]
        exact sum_congr rfl fun k _ ↦ by ring
      _ = (∑ k ∈ range (n + 1), r k * (S ^ 2) ^ k) * (C ^ (u : ℂ) * S ^ (v : ℂ)) := by
        rw [show (∑ k ∈ range (n + 1), l k * (C ^ 2) ^ k) =
          ∑ k ∈ range (n + 1), r k * (S ^ 2) ^ k from href]
      _ = _ := by
        rw [sum_mul]
        exact sum_congr rfl fun k _ ↦ by ring
  have hleft (k : ℕ) (_ : k ∈ range (n + 1)) :
      IntervalIntegrable (fun x ↦ l k * halfAngleWeight (a k) v x) volume 0 π :=
    (halfAngleWeight_integrable (a k) v (ha k) hv').const_mul _
  have hright (k : ℕ) (_ : k ∈ range (n + 1)) :
      IntervalIntegrable (fun x ↦ r k * halfAngleWeight u (b k) x) volume 0 π :=
    (halfAngleWeight_integrable u (b k) hu' (hb k)).const_mul _
  have hsum := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) Real.pi_pos.le hpoint
  rw [intervalIntegral.integral_finsetSum hleft, intervalIntegral.integral_finsetSum hright] at hsum
  simp only [intervalIntegral.integral_const_mul] at hsum
  let scale : ℂ := (2 : ℂ) ^ (-(u : ℂ) - (v : ℂ)) * Real.pi
  have hscale : scale ≠ 0 := mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)) (by exact_mod_cast Real.pi_ne_zero)
  -- Both shifted integrals contain the same scale. In the cosine shift use binomial symmetry
  -- to put the unshifted parameter in the denominator, as in Equation (35).
  apply mul_right_cancel₀ hscale
  rw [sum_mul, sum_mul]
  refine Eq.trans (sum_congr rfl fun k _ ↦ ?_) (hsum.trans (sum_congr rfl fun k _ ↦ ?_))
  · change _ = l k * (∫ x in (0 : ℝ)..π,
        (Real.cos (x / 2) : ℂ) ^ a k * (Real.sin (x / 2) : ℂ) ^ (v : ℂ))
    rw [integral_cos_half_cpow_mul_sin_half_cpow _ _ (ha k) hv',
      ← gammaBinom_swap ((a k + v) / 2) ((v : ℂ) / 2),
      show (a k + v) / 2 - v / 2 = a k / 2 by ring,
      show -a k - v = -(u : ℂ) - v - 2 * k by dsimp [a]; ring,
      halfAngle_scale]
    dsimp [l, a, scale]
    ring
  · change r k * (∫ x in (0 : ℝ)..π,
        (Real.cos (x / 2) : ℂ) ^ (u : ℂ) * (Real.sin (x / 2) : ℂ) ^ b k) = _
    rw [integral_cos_half_cpow_mul_sin_half_cpow _ _ hu' (hb k),
      show ((u : ℂ) + b k) / 2 = (2 * k + u + v) / 2 by dsimp [b]; ring,
      show -(u : ℂ) - b k = -(u : ℂ) - v - 2 * k by dsimp [b]; ring,
      halfAngle_scale]
    dsimp [r, b, scale]
    ring

end MetaMathlibExt
