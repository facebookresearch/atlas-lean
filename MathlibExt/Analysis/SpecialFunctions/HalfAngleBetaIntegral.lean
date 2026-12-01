/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # The complex half-angle beta integral -/

namespace MetaMathlibExt

open Complex MeasureTheory Real Set

/-- **Generalized binomial coefficient of complex arguments.** For complex numbers $u$ and $v$, the
generalized binomial coefficient is
$$
\binom{u}{v} = \frac{\Gamma(u+1)}{\Gamma(v+1)\,\Gamma(u-v+1)},
$$
where $\Gamma$ is taken to be $0$ at the non-positive integers (its poles) and division by $0$
gives $0$. In particular $\binom{u}{v} = 0$ whenever $v$ or $u - v$ is a negative integer, and at
natural arguments $\binom{u}{v}$ is the ordinary binomial coefficient.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Section 2, equation (7). -/
@[expose] public noncomputable def gammaBinom (u v : ℂ) : ℂ :=
  Complex.Gamma (u + 1) / (Complex.Gamma (v + 1) * Complex.Gamma (u - v + 1))

-- Absorb one factor of the Jacobian. The positive-base assumption is used only
-- in the open interval, so this cancellation imposes no endpoint convention.
private lemma mul_sq_cpow_half_sub_one {s : ℝ} (hs : 0 < s) (z : ℂ) :
    (s : ℂ) * ((s ^ 2 : ℝ) : ℂ) ^ ((z + 1) / 2 - 1) = (s : ℂ) ^ z := by
  have hn := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [sq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hs.le hs.le, ← Complex.cpow_add _ _ hn]
  conv_lhs => lhs; rw [← Complex.cpow_one (s : ℂ)]
  rw [← Complex.cpow_add _ _ hn]
  congr 1
  ring

private lemma sin_cos_half_pos {x : ℝ} (hx : x ∈ Ioo 0 π) :
    0 < Real.sin (x / 2) ∧ 0 < Real.cos (x / 2) :=
  ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩⟩

private lemma beta_pullback {x : ℝ} (hx : x ∈ Ioo 0 π) (u v : ℂ) :
    (Real.sin (x / 2) * Real.cos (x / 2)) •
        ((((Real.sin (x / 2) ^ 2 : ℝ) : ℂ) ^ ((v + 1) / 2 - 1)) *
          (1 - ((Real.sin (x / 2) ^ 2 : ℝ) : ℂ)) ^ ((u + 1) / 2 - 1)) =
      (Real.cos (x / 2) : ℂ) ^ u * (Real.sin (x / 2) : ℂ) ^ v := by
  obtain ⟨hs, hc⟩ := sin_cos_half_pos hx
  have hsq : (1 : ℂ) - ((Real.sin (x / 2) ^ 2 : ℝ) : ℂ) = ((Real.cos (x / 2) ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast (show 1 - Real.sin (x / 2) ^ 2 = Real.cos (x / 2) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (x / 2)])
  rw [Complex.real_smul, Complex.ofReal_mul, hsq, ← mul_sq_cpow_half_sub_one hc u,
    ← mul_sq_cpow_half_sub_one hs v]
  ring

private lemma beta_parameter_pos {z : ℂ} (hz : -1 < z.re) : 0 < ((z + 1) / 2).re := by
  rw [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
  linarith

-- With t = sin²(x/2) the Jacobian is sin(x/2) cos(x/2). Transport convergence
-- along the same substitution as the integral; neither endpoint need be regular.
private lemma halfAngle_integrable_and_beta (u v : ℂ) (hu : -1 < u.re) (hv : -1 < v.re) :
    IntervalIntegrable (fun x : ℝ ↦ (Real.cos (x / 2) : ℂ) ^ u * (Real.sin (x / 2) : ℂ) ^ v)
        volume 0 π ∧
      (∫ x in (0 : ℝ)..π, (Real.cos (x / 2) : ℂ) ^ u * (Real.sin (x / 2) : ℂ) ^ v) =
        Complex.betaIntegral ((v + 1) / 2) ((u + 1) / 2) := by
  let f (x : ℝ) := Real.sin (x / 2) ^ 2
  let d (x : ℝ) := Real.sin (x / 2) * Real.cos (x / 2)
  let g (t : ℝ) := (t : ℂ) ^ ((v + 1) / 2 - 1) * (1 - (t : ℂ)) ^ ((u + 1) / 2 - 1)
  have hder (x : ℝ) : HasDerivAt f (d x) x := by
    convert! (((hasDerivAt_id x).div_const 2).sin.pow 2) using 1
    dsimp [d]
    ring
  have hc : ContinuousOn f (uIcc 0 π) := fun x _ ↦ (hder x).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ Ioo (min 0 π) (max 0 π), HasDerivAt f (d x) x := fun x _ ↦ hder x
  have hp : ∀ x ∈ Ioo (min 0 π) (max 0 π), 0 ≤ d x := by
    rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le]
    exact fun x hx ↦ mul_nonneg (sin_cos_half_pos hx).1.le (sin_cos_half_pos hx).2.le
  have he : EqOn (fun x ↦ d x • (g ∘ f) x)
      (fun x ↦ (Real.cos (x / 2) : ℂ) ^ u * (Real.sin (x / 2) : ℂ) ^ v) (Ioo 0 π) :=
    fun _ hx ↦ beta_pullback hx u v
  have h0 : f 0 = 0 := by simp [f]
  have hπ : f π = 1 := by simp [f]
  constructor
  · apply IntervalIntegrable.congr_uIoo _ (uIoo_of_le Real.pi_pos.le ▸ he)
    apply (intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg hc hd hp).2
    rw [h0, hπ]
    exact Complex.betaIntegral_convergent (beta_parameter_pos hv) (beta_parameter_pos hu)
  · rw [← intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le he,
      intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg hc hd hp, h0, hπ]
    rfl

-- Legendre duplication in the normalization of the generalized binomial.
private lemma gamma_half_eq (z : ℂ) (hz : -1 < z.re) :
    Complex.Gamma ((z + 1) / 2) =
      (2 : ℂ) ^ (-z) * (√π : ℝ) * gammaBinom z (z / 2) * Complex.Gamma (z / 2 + 1) := by
  have h := Complex.Gamma_mul_Gamma_add_half ((z + 1) / 2)
  rw [show (z + 1) / 2 + 1 / 2 = z / 2 + 1 by ring,
    show 2 * ((z + 1) / 2) = z + 1 by ring, show 1 - (z + 1) = -z by ring] at h
  have hn : Complex.Gamma (z / 2 + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    rw [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]; linarith)
  rw [gammaBinom, show z - z / 2 = z / 2 by ring]
  generalize Complex.Gamma (z / 2 + 1) = a at hn h ⊢
  apply (mul_left_inj' hn).mp
  rw [h]
  field_simp

/-- **Integral of $\cos^u(x/2)\sin^v(x/2)$ over $[0, \pi]$.** For all complex numbers $u$ and $v$
with $\operatorname{Re} u > -1$ and $\operatorname{Re} v > -1$,
$$
\int_0^\pi \cos(x/2)^u \sin(x/2)^v \, dx =
2^{-u-v} \pi \binom{u}{u/2} \binom{v}{v/2} \binom{(u+v)/2}{u/2}^{-1},
$$
where the powers are principal complex powers of the nonnegative reals $\cos(x/2)$ and
$\sin(x/2)$, and $\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\,\Gamma(a-b+1))$ is the generalized
binomial coefficient of complex arguments.

This is equation (10) of the source.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Lemma 1 (`integers-2026-A19-lem-1`). -/
public theorem integral_cos_half_cpow_mul_sin_half_cpow (u v : ℂ) (hu : -1 < u.re)
    (hv : -1 < v.re) :
    ∫ x in (0 : ℝ)..Real.pi, ((Real.cos (x / 2) : ℂ)) ^ u * ((Real.sin (x / 2) : ℂ)) ^ v =
      (2 : ℂ) ^ (-u - v) * Real.pi * gammaBinom u (u / 2) * gammaBinom v (v / 2) *
        (gammaBinom ((u + v) / 2) (u / 2))⁻¹ := by
  have hπ : ((√π : ℝ) : ℂ) ^ 2 = (π : ℂ) := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  rw [(halfAngle_integrable_and_beta u v hu hv).2, Complex.betaIntegral_eq_Gamma_mul_div _ _
    (beta_parameter_pos hv) (beta_parameter_pos hu), gamma_half_eq v hv, gamma_half_eq u hu,
    show (v + 1) / 2 + (u + 1) / 2 = (u + v) / 2 + 1 by ring,
    show -u - v = -u + -v by ring, Complex.cpow_add _ _ (by norm_num)]
  conv_rhs => enter [2, 1]; unfold gammaBinom
  rw [inv_div, show (u + v) / 2 - u / 2 = v / 2 by ring, ← hπ]
  ring

/-- **Convolution of generalized central binomial coefficients.** For complex numbers $u$ and
$w$ write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\,\Gamma(u-w+1))$ for the generalized
binomial coefficient, which is the ordinary binomial coefficient at natural arguments. For
every natural number $n$ and every real number $v > -1$,
$$\sum_{k=0}^{n} \binom{n}{k} \binom{2k+v}{(2k+v)/2} \binom{2n-2k+v}{(2n-2k+v)/2}
\binom{n+v}{(2k+v)/2}^{-1} = 2^{2n} \binom{v}{v/2}.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 6 (`integers-2026-A19-thm-6`). -/
public theorem sum_choose_gammaBinom_convolution (n : ℕ) (v : ℝ) (hv : -1 < v) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * gammaBinom (2 * k + v) ((2 * k + v) / 2) *
          gammaBinom (2 * n - 2 * k + v) ((2 * n - 2 * k + v) / 2) *
          (gammaBinom (n + v) ((2 * k + v) / 2))⁻¹ =
      2 ^ (2 * n) * gammaBinom v (v / 2) := by
  let a (k : ℕ) : ℂ := 2 * k + v
  let b (k : ℕ) : ℂ := 2 * n - 2 * k + v
  let f (u w : ℂ) (x : ℝ) : ℂ := (Real.cos (x / 2) : ℂ) ^ u * (Real.sin (x / 2) : ℂ) ^ w
  let c : ℂ := (2 : ℂ) ^ (-2 * n - 2 * v : ℂ) * Real.pi
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  have hc : c ≠ 0 := mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl htwo))
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have ha (k : ℕ) : -1 < (a k).re := by
    simp [a, Complex.mul_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hb (k : ℕ) (hk : k ≤ n) : -1 < (b k).re := by
    simp [b, Complex.mul_re]
    linarith [Nat.cast_le (α := ℝ).2 hk]
  have hpoint : EqOn
      (fun x ↦ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * f (a k) (b k) x)
      (f v v) (Ioo 0 π) := by
    intro x hx
    let C : ℂ := Real.cos (x / 2)
    let S : ℂ := Real.sin (x / 2)
    obtain ⟨hs, hc'⟩ := sin_cos_half_pos hx
    have hC : C ≠ 0 := Complex.ofReal_ne_zero.mpr hc'.ne'
    have hS : S ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hsq : C ^ 2 + S ^ 2 = 1 := by
      dsimp [C, S]
      rw [add_comm]
      exact_mod_cast Real.sin_sq_add_cos_sq (x / 2)
    change (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (C ^ a k * S ^ b k)) =
      C ^ (v : ℂ) * S ^ (v : ℂ)
    calc
      _ = ∑ k ∈ Finset.range (n + 1),
          ((C ^ 2) ^ k * (S ^ 2) ^ (n - k) * n.choose k) * (C ^ (v : ℂ) * S ^ (v : ℂ)) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show a k = (k : ℂ) * 2 + v by dsimp [a]; ring,
          show b k = ((n - k : ℕ) : ℂ) * 2 + v by dsimp [b]; rw [Nat.cast_sub hkn]; ring,
          Complex.cpow_add _ _ hC, Complex.cpow_add _ _ hS, Complex.cpow_nat_mul,
          Complex.cpow_nat_mul, Complex.cpow_two, Complex.cpow_two]
        ring
      _ = _ := by rw [← Finset.sum_mul, ← add_pow, hsq, one_pow, one_mul]
  have hsum : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) *
      (∫ x in (0 : ℝ)..π, f (a k) (b k) x)) = ∫ x in (0 : ℝ)..π, f v v x := by
    rw [← intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le hpoint,
      intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const_mul]
    · intro k hk
      exact ((halfAngle_integrable_and_beta _ _ (ha k)
        (hb k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))).1).const_mul _
  apply (mul_left_inj' hc).mp
  calc
    _ = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) *
        (∫ x in (0 : ℝ)..π, f (a k) (b k) x) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      change _ = (n.choose k : ℂ) * (∫ x in (0 : ℝ)..π,
        (Real.cos (x / 2) : ℂ) ^ a k * (Real.sin (x / 2) : ℂ) ^ b k)
      rw [integral_cos_half_cpow_mul_sin_half_cpow _ _ (ha k)
        (hb k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))),
        show (a k + b k) / 2 = (n : ℂ) + v by dsimp [a, b]; ring,
        show -a k - b k = -2 * (n : ℂ) - 2 * v by dsimp [a, b]; ring]
      dsimp [a, b, c]
      ring
    _ = ∫ x in (0 : ℝ)..π, f v v x := hsum
    _ = _ := by
      have hv' : -1 < (v : ℂ).re := by simpa only [Complex.ofReal_re] using hv
      have hcentral : gammaBinom v ((v : ℂ) / 2) ≠ 0 := by
        rw [gammaBinom, show (v : ℂ) - v / 2 = v / 2 by ring]
        apply div_ne_zero
        · apply Complex.Gamma_ne_zero_of_re_pos
          simpa only [Complex.add_re, Complex.ofReal_re, Complex.one_re] using
            (show 0 < v + 1 by linarith)
        · have h : Complex.Gamma ((v : ℂ) / 2 + 1) ≠ 0 := by
            apply Complex.Gamma_ne_zero_of_re_pos
            simp only [Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.one_re]
            linarith
          exact mul_ne_zero h h
      have hscale : (2 : ℂ) ^ (-(v : ℂ) - v) * Real.pi = c * (2 : ℂ) ^ (2 * n) := by
        dsimp [c]
        rw [← Complex.cpow_natCast (2 : ℂ) (2 * n), mul_right_comm,
          ← Complex.cpow_add _ _ htwo]
        congr 2
        push_cast
        ring
      change (∫ x in (0 : ℝ)..π, (Real.cos (x / 2) : ℂ) ^ (v : ℂ) *
        (Real.sin (x / 2) : ℂ) ^ (v : ℂ)) = _
      rw [integral_cos_half_cpow_mul_sin_half_cpow _ _ hv' hv',
        show ((v : ℂ) + v) / 2 = v by ring, hscale]
      simp only [mul_assoc, mul_inv_cancel₀ hcentral, mul_one]
      ring

end MetaMathlibExt
