/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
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

end MetaMathlibExt
