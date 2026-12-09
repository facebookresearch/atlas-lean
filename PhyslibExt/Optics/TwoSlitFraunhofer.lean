/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import PhyslibExt.ClassicalMechanics.WaveEquation.WaveConventions

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Order.Interval.Set.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


public section

/-!
# Fraunhofer diffraction by two finite-width slits

Scalar far-field diffraction from two uniformly illuminated slits.

## i. Overview

`PhyslibExt.Physics.twoSlit_fraunhofer_pattern` specifies the aperture integral,
normalised intensity, fringe orders, angular extrema and screen-coordinate limit
for a positive wavelength, positive slit width and centre separation at least the width.

## ii. Key results

- `PhyslibExt.Physics.twoSlit_fraunhofer_pattern`.

## iii. Table of contents

- A. Aperture integral and diffraction pattern

## iv. References

R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
New Millennium Edition (Basic Books, 2010), Vol. I, §§30-1, 30-6 and 29-5,
https://www.feynmanlectures.caltech.edu/I_30.html and
https://www.feynmanlectures.caltech.edu/I_29.html; T. Young, *Experiments and calculations
relative to physical optics*, Philosophical Transactions 94 (1804), 1–16,
doi:10.1098/rstl.1804.0001.
-/

open Filter MeasureTheory
open scoped Topology

namespace PhyslibExt.Physics

/-! ## A. Aperture integral and diffraction pattern -/

private lemma sinc_zero_iff (x : ℝ) :
    Real.sinc x = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ x = (n : ℝ) * Real.pi := by
  by_cases hx : x = 0
  · subst x
    simp [Real.pi_ne_zero]
  · rw [Real.sinc_of_ne_zero hx, div_eq_zero_iff, or_iff_left hx,
      Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, by intro h; subst n; simp at hn; exact hx hn.symm, hn.symm⟩
    · rintro ⟨n, _, hn⟩
      exact ⟨n, hn.symm⟩

private lemma cos_sq_one_iff (x : ℝ) :
    Real.cos x ^ 2 = 1 ↔ ∃ m : ℤ, x = (m : ℝ) * Real.pi := by
  have h : Real.cos x ^ 2 = 1 ↔ |Real.cos x| = 1 := by
    constructor
    · intro h
      have h' : |Real.cos x| ^ 2 = 1 := by simpa using h
      nlinarith [abs_nonneg (Real.cos x)]
    · intro h
      nlinarith [sq_abs (Real.cos x)]
  simpa only [eq_comm] using h.trans Real.abs_cos_eq_one_iff

private lemma envelope_zero (lam a θ : ℝ) (hlam : 0 < lam) :
    Real.sinc (Real.pi * a * Real.sin θ / lam) = 0 ↔
      ∃ n : ℤ, n ≠ 0 ∧ a * Real.sin θ = (n : ℝ) * lam := by
  rw [sinc_zero_iff]
  constructor
  · rintro ⟨n, hn, h⟩
    refine ⟨n, hn, ?_⟩
    have h' := (div_eq_iff hlam.ne').mp h
    nlinarith [Real.pi_pos]
  · rintro ⟨n, hn, h⟩
    refine ⟨n, hn, ?_⟩
    rw [div_eq_iff hlam.ne']
    nlinarith [Real.pi_pos]

private lemma fringe_one (lam d θ : ℝ) (hlam : 0 < lam) :
    Real.cos (2 * Real.pi * d * Real.sin θ / lam / 2) ^ 2 = 1 ↔
      ∃ m : ℤ, d * Real.sin θ = (m : ℝ) * lam := by
  rw [cos_sq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h' := (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).mp hm
    have h'' := (div_eq_iff hlam.ne').mp h'
    nlinarith [Real.pi_pos]
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    field_simp
    nlinarith [Real.pi_pos]

private lemma fringe_zero (lam d θ : ℝ) (hlam : 0 < lam) :
    Real.cos (2 * Real.pi * d * Real.sin θ / lam / 2) = 0 ↔
      ∃ m : ℤ, d * Real.sin θ = ((m : ℝ) + 1 / 2) * lam := by
  rw [Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h' := (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).mp hm
    have h'' := (div_eq_iff hlam.ne').mp h'
    nlinarith [Real.pi_pos]
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    field_simp
    nlinarith [Real.pi_pos]

private lemma accessible (lam d : ℝ) (hlam : 0 < lam) (hd : 0 < d) (m : ℤ) :
    (∃ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
      d * Real.sin θ = (m : ℝ) * lam) ↔ |(m : ℝ)| * lam ≤ d := by
  constructor
  · rintro ⟨θ, _, hθ⟩
    have h := Real.abs_sin_le_one θ
    have h' : |(m : ℝ)| * lam = d * |Real.sin θ| := by
      have := congrArg abs hθ
      simpa [abs_mul, abs_of_pos hd, abs_of_pos hlam, mul_comm] using this.symm
    rw [h']
    nlinarith
  · intro hm
    have hr : |(m : ℝ) * lam / d| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_pos hlam, abs_of_pos hd, div_le_iff₀ hd, one_mul]
      exact hm
    refine ⟨Real.arcsin ((m : ℝ) * lam / d), Real.arcsin_mem_Icc _, ?_⟩
    rw [Real.sin_arcsin (abs_le.mp hr).1 (abs_le.mp hr).2]
    field_simp

private lemma screen_limit (L : ℝ) (hL : 0 < L) :
    Tendsto (fun y : ℝ => Real.sin (Real.arctan (y / L)) / (y / L))
      (𝓝[≠] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun y : ℝ => (Real.sqrt (1 + (y / L) ^ 2))⁻¹) 0 := by
    fun_prop (disch := positivity)
  have hlim : Tendsto (fun y : ℝ => (Real.sqrt (1 + (y / L) ^ 2))⁻¹)
      (𝓝[≠] 0) (𝓝 1) := by
    simpa using hcont.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : y / L ≠ 0 := div_ne_zero hy hL.ne'
  rw [Real.sin_arctan, div_right_comm, div_self hy', one_div]

private lemma central_at_order (lam a d θ : ℝ) (hlam : 0 < lam) (ha : 0 < a)
    (hd : 0 < d) (m : ℤ) (hm : d * Real.sin θ = (m : ℝ) * lam) :
    |a * Real.sin θ| < lam ↔ |(m : ℝ)| < d / a := by
  have hs : Real.sin θ = (m : ℝ) * lam / d := by
    apply (eq_div_iff hd.ne').mpr
    linarith
  rw [hs, abs_mul, abs_div, abs_mul, abs_of_pos ha, abs_of_pos hlam, abs_of_pos hd]
  simp only [← mul_div_assoc]
  rw [div_lt_iff₀ hd, lt_div_iff₀ ha]
  constructor <;> intro h
  · apply (mul_lt_mul_iff_right₀ hlam).mp
    nlinarith
  · nlinarith

private lemma integer_abs_lt (r : ℝ) (m : ℤ) :
    |(m : ℝ)| < r ↔ m ∈ Set.Ioo (-⌈r⌉) ⌈r⌉ := by
  rw [abs_lt, Set.mem_Ioo]
  have h : -r < (m : ℝ) ↔ -⌈r⌉ < m := by
    rw [neg_lt, ← Int.cast_neg, ← Int.lt_ceil]
    omega
  rw [h, ← Int.lt_ceil]

private lemma central_count (r : ℝ) (hr : 0 < r) :
    (({m : ℤ | |(m : ℝ)| < r}).ncard : ℤ) = 2 * ⌈r⌉ - 1 := by
  have heq : {m : ℤ | |(m : ℝ)| < r} = Set.Ioo (-⌈r⌉) ⌈r⌉ := by
    ext m
    exact integer_abs_lt r m
  rw [heq, Set.ncard_Ioo, Int.card_Ioo_of_lt]
  · omega
  · have := (Int.ceil_pos).mpr hr
    omega

private lemma envelope_differentiable (lam a θ : ℝ)
    (hβ : Real.pi * a * Real.sin θ / lam ≠ 0) :
    DifferentiableAt ℝ (fun t : ℝ => Real.sinc (Real.pi * a * Real.sin t / lam) ^ 2) θ := by
  have h : DifferentiableAt ℝ Real.sinc (Real.pi * a * Real.sin θ / lam) := by
    rw [Real.sinc_eq_dslope]
    exact (differentiableAt_dslope_of_ne hβ).mpr Real.differentiableAt_sin
  have hlam : lam ≠ 0 := by intro h; simp [h] at hβ
  have hi : DifferentiableAt ℝ (fun t : ℝ => Real.pi * a * Real.sin t / lam) θ := by
    fun_prop
  exact (h.comp θ hi).pow 2

private lemma fringe_derivative (c θ : ℝ) (hg : Real.cos (c * Real.sin θ) ^ 2 = 1) :
    HasDerivAt (fun t : ℝ => Real.cos (c * Real.sin t) ^ 2) 0 θ := by
  have hs : Real.sin (c * Real.sin θ) = 0 := by
    nlinarith [Real.sin_sq_add_cos_sq (c * Real.sin θ)]
  simpa [hs] using! ((Real.hasDerivAt_cos (c * Real.sin θ)).comp θ
    ((Real.hasDerivAt_sin θ).const_mul c)).pow 2

private lemma sin_sub_mul_cos_pos (x : ℝ) (hx : 0 < x) (hπ : x < Real.pi) :
    0 < Real.sin x - x * Real.cos x := by
  by_cases hhalf : x < Real.pi / 2
  · have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhalf⟩
    have ht := Real.lt_tan hx hhalf
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at ht
    linarith
  · have hcos : Real.cos x ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_not_gt hhalf) (by linarith [Real.pi_pos])
    have hsin := Real.sin_pos_of_pos_of_lt_pi hx hπ
    nlinarith only [hsin, mul_nonpos_of_nonneg_of_nonpos hx.le hcos]

private lemma sinc_hasDerivAt (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt Real.sinc ((Real.cos x * x - Real.sin x) / x ^ 2) x := by
  have h : HasDerivAt (fun t : ℝ => Real.sin t / t)
      ((Real.cos x * x - Real.sin x) / x ^ 2) x := by
    simpa using! (Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hx] with t ht
  exact Real.sinc_of_ne_zero ht

private lemma envelope_sign (c θ : ℝ) (hc : 0 < c)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hθzero : θ ≠ 0)
    (hcentral : |c * Real.sin θ| < Real.pi) :
    θ * deriv (fun t : ℝ => Real.sinc (c * Real.sin t) ^ 2) θ < 0 := by
  have hs : Real.sin θ ≠ 0 := by
    intro hs
    apply hθzero
    exact (Real.sin_eq_zero_iff_of_lt_of_lt
      (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2, Real.pi_pos])).mp hs
  have hq : c * Real.sin θ ≠ 0 := mul_ne_zero hc.ne' hs
  have hInner : HasDerivAt (fun t : ℝ => c * Real.sin t) (c * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul c
  have hComp : HasDerivAt (fun t : ℝ => Real.sinc (c * Real.sin t))
      (((Real.cos (c * Real.sin θ) * (c * Real.sin θ) - Real.sin (c * Real.sin θ)) /
          (c * Real.sin θ) ^ 2) * (c * Real.cos θ)) θ := by
    simpa only [Function.comp_def] using!
      (sinc_hasDerivAt (c * Real.sin θ) hq).comp θ hInner
  have hE : HasDerivAt (fun t : ℝ => Real.sinc (c * Real.sin t) ^ 2)
      (2 * Real.sinc (c * Real.sin θ) *
        (((Real.cos (c * Real.sin θ) * (c * Real.sin θ) - Real.sin (c * Real.sin θ)) /
          (c * Real.sin θ) ^ 2) * (c * Real.cos θ))) θ := by
    simpa using! hComp.pow 2
  have hcos := Real.cos_pos_of_mem_Ioo hθ
  have hsinc := Real.sinc_pos hcentral
  have hsign : θ * (Real.cos (c * Real.sin θ) * (c * Real.sin θ) -
      Real.sin (c * Real.sin θ)) < 0 := by
    rcases lt_or_gt_of_ne hθzero with hneg | hpos
    · have hsin : Real.sin θ < 0 := by
        have h := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg)
          (by linarith [hθ.1, Real.pi_pos])
        simpa using h
      have hqneg : c * Real.sin θ < 0 := mul_neg_of_pos_of_neg hc hsin
      have h := sin_sub_mul_cos_pos (-(c * Real.sin θ)) (neg_pos.mpr hqneg)
        (by linarith only [(abs_lt.mp hcentral).1])
      simp only [Real.sin_neg, Real.cos_neg] at h
      have hbr : 0 < Real.cos (c * Real.sin θ) * (c * Real.sin θ) -
          Real.sin (c * Real.sin θ) := by linarith only [h]
      exact mul_neg_of_neg_of_pos hneg hbr
    · have hsin := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [hθ.2, Real.pi_pos])
      have hqpos : 0 < c * Real.sin θ := mul_pos hc hsin
      have h := sin_sub_mul_cos_pos (c * Real.sin θ) hqpos (abs_lt.mp hcentral).2
      have hbr : Real.cos (c * Real.sin θ) * (c * Real.sin θ) -
          Real.sin (c * Real.sin θ) < 0 := by linarith only [h]
      exact mul_neg_of_pos_of_neg hpos hbr
  rw [hE.deriv]
  have hden : 0 < (c * Real.sin θ) ^ 2 := sq_pos_of_ne_zero hq
  have hp : 0 < 2 * Real.sinc (c * Real.sin θ) * (c * Real.cos θ) :=
    mul_pos (mul_pos (by norm_num) hsinc) (mul_pos hc hcos)
  have h := mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hsign hden) hp
  convert h using 1; ring

private lemma inward_maximum (f : ℝ → ℝ) (lo θ : ℝ) (hlo : lo < θ)
    (hf : Continuous f) (hlow : f lo ≤ f θ)
    (hd : HasDerivAt f (deriv f θ) θ) (hneg : deriv f θ < 0) :
    ∃ φ ∈ Set.Ioo lo θ, IsLocalMax f φ ∧ f θ < f φ := by
  have hs : ∀ᶠ y in 𝓝[<] θ, slope f θ y < 0 :=
    (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE θ)).eventually (gt_mem_nhds hneg)
  have hylo : ∀ᶠ y in 𝓝[<] θ, lo < y :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Ioi_mem_nhds hlo : ∀ᶠ y in 𝓝 θ, lo < y)
  obtain ⟨y, hy⟩ := (hs.and (hylo.and self_mem_nhdsWithin)).exists
  have hyt : y < θ := hy.2.2
  have hyf : f θ < f y := by
    have h := hy.1
    rw [slope_def_field, div_lt_iff_of_neg (sub_neg.mpr hyt)] at h
    linarith
  obtain ⟨φ, hφ, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hlo.le) hf.continuousOn
  have hyφ : f y ≤ f φ := hmax ⟨hy.2.1.le, hyt.le⟩
  have hlt : f θ < f φ := hyf.trans_le hyφ
  have hloφ : lo < φ := lt_of_le_of_ne hφ.1 (by
    intro heq
    subst φ
    exact (not_lt_of_ge hlow) hlt)
  have hφθ : φ < θ := lt_of_le_of_ne hφ.2 (by
    intro heq
    subst φ
    exact (lt_irrefl _) hlt)
  exact ⟨φ, ⟨hloφ, hφθ⟩, hmax.isLocalMax (Icc_mem_nhds hloφ hφθ), hlt⟩

private lemma aperture_integral (a d t : ℝ) (ha : 0 < a) (hd : a ≤ d) :
    (∫ y in Set.Icc (-d / 2 - a / 2) (-d / 2 + a / 2) ∪
      Set.Icc (d / 2 - a / 2) (d / 2 + a / 2),
      Complex.exp (-Complex.I * ((t * y : ℝ) : ℂ))) =
      ((2 * a * Real.sinc (t * a / 2) * Real.cos (t * d / 2) : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun y => Complex.exp (-Complex.I * ((t * y : ℝ) : ℂ))
  have hf : Continuous f := by fun_prop
  have hdis : Disjoint (Set.Ioc (-d / 2 - a / 2) (-d / 2 + a / 2))
      (Set.Ioc (d / 2 - a / 2) (d / 2 + a / 2)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    simp only [Set.mem_Ioc] at hx hy
    linarith
  have hae : Set.Icc (-d / 2 - a / 2) (-d / 2 + a / 2) ∪
      Set.Icc (d / 2 - a / 2) (d / 2 + a / 2) =ᵐ[volume]
      Set.Ioc (-d / 2 - a / 2) (-d / 2 + a / 2) ∪
      Set.Ioc (d / 2 - a / 2) (d / 2 + a / 2) := by
    filter_upwards [Ioc_ae_eq_Icc (μ := volume) (a := -d / 2 - a / 2)
      (b := -d / 2 + a / 2),
      Ioc_ae_eq_Icc (μ := volume) (a := d / 2 - a / 2) (b := d / 2 + a / 2)]
      with x hx hy
    simp only [Set.mem_union]
    rw [hx, hy]
  change (∫ y in _, f y) = _
  rw [setIntegral_congr_set hae,
    setIntegral_union hdis measurableSet_Ioc
      (hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self),
    ← intervalIntegral.integral_of_le (by linarith : -d / 2 - a / 2 ≤ -d / 2 + a / 2),
    ← intervalIntegral.integral_of_le (by linarith : d / 2 - a / 2 ≤ d / 2 + a / 2)]
  by_cases ht : t = 0
  · simp [f, ht]
    ring
  have hc : -Complex.I * (t : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr ht)
  have hfun : f = fun y : ℝ => Complex.exp ((-Complex.I * (t : ℂ)) * (y : ℂ)) := by
    ext y
    simp [f, mul_assoc]
  rw [hfun, integral_exp_mul_complex hc, integral_exp_mul_complex hc,
    Real.sinc_of_ne_zero (by exact div_ne_zero (mul_ne_zero ht ha.ne') (by norm_num))]
  have hexp : ∀ x : ℝ, Complex.exp (-Complex.I * (x : ℂ)) =
      ((Real.cos x : ℝ) : ℂ) - ((Real.sin x : ℝ) : ℂ) * Complex.I := by
    intro x
    rw [show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [sub_eq_add_neg]
  simp only [mul_assoc, ← Complex.ofReal_mul]
  rw [hexp, hexp, hexp, hexp]
  have h1 : t * (-d / 2 + a / 2) = -(t * d / 2) + t * a / 2 := by ring
  have h2 : t * (-d / 2 - a / 2) = -(t * d / 2) - t * a / 2 := by ring
  have h3 : t * (d / 2 + a / 2) = t * d / 2 + t * a / 2 := by ring
  have h4 : t * (d / 2 - a / 2) = t * d / 2 - t * a / 2 := by ring
  rw [h1, h2, h3, h4]
  simp only [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub, Real.cos_neg,
    Real.sin_neg]
  push_cast
  field_simp [ha.ne', ht]
  ring


/-- In the scalar Fraunhofer model, two slits of width `a > 0`, centred at `±d/2` with
`d ≥ a`, are illuminated uniformly, coherently and normally at wavelength `λ > 0`.
The aperture integral has amplitude `2a sinc(β) cos(δ/2)`, with
`β = π a sin θ / λ` and `δ = 2π d sin θ / λ`. Its normalised squared norm is the
single-slit envelope times the two-source fringe factor, including at the origin.

The conclusions record the zeros, fringe orders and their intensities, accessible and missing
orders, and the finite central-lobe order count. Angular extrema are stated on
`(-π/2, π/2)`: grazing incidence is excluded because `cos θ = 0` there. At every noncentral
fringe maximum inside the central envelope lobe, the envelope derivative is nonzero and points
toward the centre; a larger local maximum exists in the inward half of that fringe. Outside
the central lobe, a coincident envelope critical point is also a critical point of the intensity.

For a screen at distance `L > 0`, `sin(arctan(y/L)) / (y/L) → 1` as `y → 0`, and the
paraxial fringe orders have spacing `λ L / d`. This limit specifies the small-angle substitution;
the spacing equality concerns the substituted model. No numerical tolerance is assigned to the
source's qualitative small-angle or far-field estimates.

The aperture model neglects polarisation, edge fields and the obliquity factor. Its physical
use requires the Fraunhofer regime `L ≫ (d+a)^2/λ`; neglecting edge fields is appropriate for
`a ≫ λ`, and omitting obliquity is appropriate at small angles. These are modelling limitations,
not a deduction from Maxwell's equations. Finite incoherent sources or limited temporal coherence
can reduce contrast; the integral here assumes ideal coherence.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
New Millennium Edition (Basic Books, 2010), Vol. I, §§30-1, 30-6 and 29-5,
https://www.feynmanlectures.caltech.edu/I_30.html and
https://www.feynmanlectures.caltech.edu/I_29.html; T. Young, *Experiments and calculations
relative to physical optics*, Philosophical Transactions 94 (1804), 1–16,
doi:10.1098/rstl.1804.0001. -/
public theorem twoSlit_fraunhofer_pattern {lam a d : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hd : a ≤ d) :
    let k := PhyslibExt.ClassicalMechanics.WaveEquation.WaveConventions.wavenumber lam
    let apertures : Set ℝ :=
      Set.Icc (-d / 2 - a / 2) (-d / 2 + a / 2) ∪
        Set.Icc (d / 2 - a / 2) (d / 2 + a / 2)
    let A : ℝ → ℂ := fun θ =>
      ∫ y in apertures, Complex.exp (-Complex.I * ((k * y * Real.sin θ : ℝ) : ℂ))
    let β : ℝ → ℝ := fun θ => Real.pi * a * Real.sin θ / lam
    let δ : ℝ → ℝ := fun θ => 2 * Real.pi * d * Real.sin θ / lam
    let E : ℝ → ℝ := fun θ => Real.sinc (β θ) ^ 2
    let G : ℝ → ℝ := fun θ => Real.cos (δ θ / 2) ^ 2
    let F : ℝ → ℝ := fun θ => ‖A θ‖ ^ 2 / (2 * a) ^ 2
    let angles := Set.Icc (-(Real.pi / 2)) (Real.pi / 2)
    let interior := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
    let centralOrders : Set ℤ := {m | ∃ θ ∈ angles,
      d * Real.sin θ = (m : ℝ) * lam ∧ |a * Real.sin θ| < lam}
    (∀ θ : ℝ, IntegrableOn
      (fun y : ℝ => Complex.exp (-Complex.I * ((k * y * Real.sin θ : ℝ) : ℂ)))
      apertures) ∧
    (∀ θ : ℝ, A θ = ((2 * a * Real.sinc (β θ) * Real.cos (δ θ / 2) : ℝ) : ℂ)) ∧
    (∀ θ : ℝ, F θ = E θ * G θ) ∧
    F 0 = 1 ∧
    (∀ θ : ℝ, 0 ≤ F θ ∧ F θ ≤ F 0) ∧
    (∀ θ : ℝ, F θ = 0 ↔
      (∃ n : ℤ, n ≠ 0 ∧ a * Real.sin θ = (n : ℝ) * lam) ∨
      (∃ m : ℤ, d * Real.sin θ = ((m : ℝ) + 1 / 2) * lam)) ∧
    (∀ θ : ℝ, G θ = 1 ↔ ∃ m : ℤ, d * Real.sin θ = (m : ℝ) * lam) ∧
    (∀ (θ : ℝ) (m : ℤ), d * Real.sin θ = (m : ℝ) * lam →
      F θ = Real.sinc (Real.pi * (m : ℝ) * a / d) ^ 2) ∧
    (∀ m : ℤ, (∃ θ ∈ angles, d * Real.sin θ = (m : ℝ) * lam) ↔
      |(m : ℝ)| * lam ≤ d) ∧
    (∀ (θ : ℝ) (m : ℤ), m ≠ 0 → d * Real.sin θ = (m : ℝ) * lam →
      (F θ = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ (m : ℝ) * a / d = (n : ℝ))) ∧
    (∀ m : ℤ, m ∈ centralOrders ↔ |(m : ℝ)| < d / a ∧ |(m : ℝ)| * lam ≤ d) ∧
    centralOrders.Finite ∧
    (lam ≤ a →
      (∀ m : ℤ, |(m : ℝ)| < d / a → |(m : ℝ)| * lam ≤ d) ∧
      (centralOrders.ncard : ℤ) = 2 * ⌈d / a⌉ - 1) ∧
    IsLocalMax F 0 ∧
    (∀ (θ : ℝ) (m : ℤ), θ ∈ interior → d * Real.sin θ = (m : ℝ) * lam →
      |a * Real.sin θ| < lam → (IsLocalMax F θ ↔ m = 0)) ∧
    (∀ (θ : ℝ) (m : ℤ), θ ∈ interior → m ≠ 0 →
      d * Real.sin θ = (m : ℝ) * lam → |a * Real.sin θ| < lam →
      deriv F θ = deriv E θ ∧ θ * deriv E θ < 0 ∧
      ∃ φ ∈ interior, θ * φ > 0 ∧ |φ| < |θ| ∧
        |Real.sin φ - Real.sin θ| < lam / (2 * d) ∧
        IsLocalMax F φ ∧ F θ < F φ) ∧
    (∀ (θ : ℝ) (m : ℤ), θ ∈ interior → d * Real.sin θ = (m : ℝ) * lam →
      lam ≤ |a * Real.sin θ| → deriv E θ = 0 → deriv F θ = 0) ∧
    ∀ L : ℝ, 0 < L →
      Tendsto (fun y : ℝ => Real.sin (Real.arctan (y / L)) / (y / L))
        (𝓝[≠] 0) (𝓝 1) ∧
      (∀ m : ℤ,
        d * (((m : ℝ) * lam * L / d) / L) = (m : ℝ) * lam ∧
        ((m + 1 : ℤ) : ℝ) * lam * L / d - (m : ℝ) * lam * L / d = lam * L / d) ∧
      (∀ y : ℝ, Real.cos (Real.pi * d * (y / L) / lam) ^ 2 = 1 ↔
        ∃ m : ℤ, y = (m : ℝ) * lam * L / d)
    := by
  intro k apertures A β δ E G F angles interior centralOrders
  have hdpos : 0 < d := ha.trans_le hd
  have hAmp : ∀ θ : ℝ, A θ =
      ((2 * a * Real.sinc (β θ) * Real.cos (δ θ / 2) : ℝ) : ℂ) := by
    intro θ
    have h := aperture_integral a d (k * Real.sin θ) ha hd
    have hy : ∀ y : ℝ, k * y * Real.sin θ = (k * Real.sin θ) * y := by
      intro y
      ring
    have hb : k * Real.sin θ * a / 2 = β θ := by
      dsimp [k, β, PhyslibExt.ClassicalMechanics.WaveEquation.WaveConventions.wavenumber]
      ring
    have hg : k * Real.sin θ * d / 2 = δ θ / 2 := by
      dsimp [k, δ, PhyslibExt.ClassicalMechanics.WaveEquation.WaveConventions.wavenumber]
      ring
    simpa only [A, apertures, hy, hb, hg] using h
  have hFactor : ∀ θ : ℝ, F θ = E θ * G θ := by
    intro θ
    change ‖A θ‖ ^ 2 / (2 * a) ^ 2 = _
    rw [hAmp θ]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    dsimp [E, G]
    field_simp
  have hOrigin : F 0 = 1 := by
    rw [hFactor]
    simp [E, G, β, δ]
  have hBound : ∀ θ : ℝ, 0 ≤ F θ ∧ F θ ≤ F 0 := by
    intro θ
    rw [hFactor, hOrigin]
    have he : E θ ≤ 1 := by
      dsimp [E]
      nlinarith [Real.abs_sinc_le_one (β θ), sq_abs (Real.sinc (β θ)),
        abs_nonneg (Real.sinc (β θ))]
    have hg : G θ ≤ 1 := by
      dsimp [G]
      nlinarith [Real.sin_sq_add_cos_sq (δ θ / 2), sq_nonneg (Real.sin (δ θ / 2))]
    have hepos : 0 ≤ E θ := sq_nonneg _
    have hgpos : 0 ≤ G θ := sq_nonneg _
    exact ⟨mul_nonneg hepos hgpos, by nlinarith⟩
  have hFringe : ∀ θ : ℝ, G θ = 1 ↔ ∃ m : ℤ,
      d * Real.sin θ = (m : ℝ) * lam := fun θ => fringe_one lam d θ hlam
  have hOrder : ∀ (θ : ℝ) (m : ℤ), d * Real.sin θ = (m : ℝ) * lam →
      F θ = Real.sinc (Real.pi * (m : ℝ) * a / d) ^ 2 := by
    intro θ m hm
    rw [hFactor θ, (hFringe θ).mpr ⟨m, hm⟩, mul_one]
    change Real.sinc (β θ) ^ 2 = _
    have hb : β θ = Real.pi * (m : ℝ) * a / d := by
      dsimp [β]
      field_simp
      nlinarith [Real.pi_pos]
    rw [hb]
  have hCentral : ∀ m : ℤ, m ∈ centralOrders ↔
      |(m : ℝ)| < d / a ∧ |(m : ℝ)| * lam ≤ d := by
    intro m
    constructor
    · rintro ⟨θ, hθ, hm, hc⟩
      exact ⟨(central_at_order lam a d θ hlam ha hdpos m hm).mp hc,
        (accessible lam d hlam hdpos m).mp ⟨θ, hθ, hm⟩⟩
    · rintro ⟨hc, hm⟩
      obtain ⟨θ, hθ, horder⟩ := (accessible lam d hlam hdpos m).mpr hm
      exact ⟨θ, hθ, horder, (central_at_order lam a d θ hlam ha hdpos m horder).mpr hc⟩
  have hFinite : centralOrders.Finite := by
    apply (Set.finite_Ioo (-⌈d / a⌉) ⌈d / a⌉).subset
    intro m hm
    exact (integer_abs_lt (d / a) m).mp ((hCentral m).mp hm).1
  have hLocal : IsLocalMax F 0 := by
    exact Filter.Eventually.of_forall fun θ => (hBound θ).2
  have hPositive : ∀ (θ : ℝ) (m : ℤ), θ ∈ interior → 0 < θ →
      d * Real.sin θ = (m : ℝ) * lam → |a * Real.sin θ| < lam →
      HasDerivAt F (deriv F θ) θ → deriv F θ < 0 →
      ∃ φ ∈ interior, θ * φ > 0 ∧ |φ| < |θ| ∧
        |Real.sin φ - Real.sin θ| < lam / (2 * d) ∧ IsLocalMax F φ ∧ F θ < F φ := by
    intro θ m hθ hpos hm hc hderiv hnegative
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hpos
      (by linarith [hθ.2, Real.pi_pos])
    have hmpos : (0 : ℤ) < m := by
      have hm' : (0 : ℝ) < (m : ℝ) := by nlinarith [mul_pos hdpos hsin]
      exact_mod_cast hm'
    have hmone : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
    let s := Real.sin θ - lam / (2 * d)
    let lo := Real.arcsin s
    have hstep : 0 < lam / (2 * d) := div_pos hlam (by positivity)
    have hspos : 0 < s := by
      dsimp [s]
      apply (sub_pos).mpr
      apply (div_lt_iff₀ (by positivity : 0 < 2 * d)).mpr
      nlinarith
    have hssin : s < Real.sin θ := by dsimp [s]; linarith
    have hsone : s < 1 := hssin.trans_le (Real.sin_le_one θ)
    have hlo : 0 < lo := Real.arcsin_pos.mpr hspos
    have hloθ : lo < θ := by
      have h := Real.arcsin_lt_arcsin (by linarith : -1 ≤ s) hssin (Real.sin_le_one θ)
      simpa only [lo, Real.arcsin_sin hθ.1.le hθ.2.le] using h
    have hlosin : Real.sin lo = s := Real.sin_arcsin (by linarith) hsone.le
    have hloorder : d * Real.sin lo = (((m - 1 : ℤ) : ℝ) + 1 / 2) * lam := by
      rw [hlosin]
      dsimp [s]
      push_cast
      field_simp
      nlinarith
    have hGlo : G lo = 0 := by
      have h := (fringe_zero lam d lo hlam).mpr ⟨m - 1, hloorder⟩
      change Real.cos (δ lo / 2) ^ 2 = 0
      rw [h]
      norm_num
    have hFlo : F lo = 0 := by rw [hFactor, hGlo, mul_zero]
    have hFθ : 0 < F θ := by
      rw [hFactor, (hFringe θ).mpr ⟨m, hm⟩, mul_one]
      apply sq_pos_of_pos
      apply Real.sinc_pos
      change |Real.pi * a * Real.sin θ / lam| < Real.pi
      rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos ha,
        abs_of_pos hlam, div_lt_iff₀ hlam]
      have h := mul_lt_mul_of_pos_left hc Real.pi_pos
      simpa only [abs_mul, abs_of_pos ha, mul_assoc] using h
    have hcont : Continuous F := by
      have hf : F = fun t => E t * G t := funext hFactor
      rw [hf]
      dsimp [E, G, β, δ]
      fun_prop
    obtain ⟨φ, hφ, hmax, hgt⟩ := inward_maximum F lo θ hloθ hcont
      (by rw [hFlo]; exact hFθ.le) hderiv hnegative
    have hφpos : 0 < φ := hlo.trans hφ.1
    have hφinterior : φ ∈ interior := ⟨by linarith [Real.pi_pos], hφ.2.trans hθ.2⟩
    have hφsinlo : Real.sin lo < Real.sin φ :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hloθ.le.trans hθ.2.le⟩
        ⟨hφinterior.1.le, hφinterior.2.le⟩ hφ.1
    have hφsinθ : Real.sin φ < Real.sin θ :=
      Real.strictMonoOn_sin ⟨hφinterior.1.le, hφinterior.2.le⟩
        ⟨hθ.1.le, hθ.2.le⟩ hφ.2
    refine ⟨φ, hφinterior, mul_pos hpos hφpos, ?_, ?_, hmax, hgt⟩
    · simpa only [abs_of_pos hpos, abs_of_pos hφpos] using hφ.2
    · rw [abs_of_neg (sub_neg.mpr hφsinθ)]
      rw [hlosin] at hφsinlo
      dsimp [s] at hφsinlo
      linarith
  have hShift : ∀ (θ : ℝ) (m : ℤ), θ ∈ interior → m ≠ 0 →
      d * Real.sin θ = (m : ℝ) * lam → |a * Real.sin θ| < lam →
      deriv F θ = deriv E θ ∧ θ * deriv E θ < 0 ∧
      ∃ φ ∈ interior, θ * φ > 0 ∧ |φ| < |θ| ∧
        |Real.sin φ - Real.sin θ| < lam / (2 * d) ∧
        IsLocalMax F φ ∧ F θ < F φ := by
    intro θ m hθ hmzero hm hc
    have hθzero : θ ≠ 0 := by
      intro h
      subst θ
      simp only [Real.sin_zero, mul_zero] at hm
      have hm' : (m : ℝ) = 0 := by nlinarith
      exact hmzero (Int.cast_eq_zero.mp hm')
    have hs : Real.sin θ ≠ 0 := by
      intro h
      have hm' : (m : ℝ) = 0 := by rw [h, mul_zero] at hm; nlinarith
      exact hmzero (Int.cast_eq_zero.mp hm')
    have hβ : β θ ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero ha.ne') hs) hlam.ne'
    have hE : DifferentiableAt ℝ E θ := envelope_differentiable lam a θ hβ
    have hg : G = fun t : ℝ => Real.cos ((Real.pi * d / lam) * Real.sin t) ^ 2 := by
      ext t
      dsimp [G, δ]
      congr 2
      ring
    have hG : HasDerivAt G 0 θ := by
      rw [hg]
      apply fringe_derivative
      simpa only [hg] using (hFringe θ).mpr ⟨m, hm⟩
    have hF : HasDerivAt F (deriv E θ) θ := by
      have hf : F = fun t => E t * G t := funext hFactor
      rw [hf]
      simpa [(hFringe θ).mpr ⟨m, hm⟩] using! hE.hasDerivAt.mul hG
    have heq : E = fun t : ℝ => Real.sinc ((Real.pi * a / lam) * Real.sin t) ^ 2 := by
      ext t
      dsimp [E, β]
      congr 2
      ring
    have hcentral : |(Real.pi * a / lam) * Real.sin θ| < Real.pi := by
      have heq : (Real.pi * a / lam) * Real.sin θ =
          Real.pi * (a * Real.sin θ) / lam := by ring
      rw [heq, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hlam,
        div_lt_iff₀ hlam]
      exact mul_lt_mul_of_pos_left hc Real.pi_pos
    have hsign : θ * deriv E θ < 0 := by
      rw [heq]
      exact envelope_sign (Real.pi * a / lam) θ (div_pos (mul_pos Real.pi_pos ha) hlam)
        hθ hθzero hcentral
    refine ⟨hF.deriv, hsign, ?_⟩
    rcases lt_or_gt_of_ne hθzero with hnegative | hpositive
    · have hEven : ∀ x : ℝ, F (-x) = F x := by
        intro x
        rw [hFactor, hFactor]
        simp [E, G, β, δ, neg_div]
      have hinner : HasDerivAt (fun x : ℝ => -x) (-1) (-θ) := hasDerivAt_neg _
      have hFn : HasDerivAt F (-deriv E θ) (-θ) := by
        have h : HasDerivAt (fun x : ℝ => F (-x)) (-deriv E θ) (-θ) := by
          simpa using! hF.comp_of_eq (-θ) hinner (by simp)
        simpa only [hEven] using h
      obtain ⟨φ, hφ, hsignφ, habs, hdist, hmax, hgt⟩ :=
        hPositive (-θ) (-m) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
          (neg_pos.mpr hnegative) (by simpa using congrArg Neg.neg hm)
          (by simpa using hc) (by simpa only [hFn.deriv] using hFn)
          (by rw [hFn.deriv]; nlinarith)
      refine ⟨-φ, ⟨by linarith [hφ.2], by linarith [hφ.1]⟩, ?_, ?_, ?_, ?_, ?_⟩
      · nlinarith
      · simpa only [abs_neg] using habs
      · rw [Real.sin_neg] at hdist ⊢
        rw [show -Real.sin φ - Real.sin θ = -(Real.sin φ - -Real.sin θ) by ring, abs_neg]
        exact hdist
      · have ht : Tendsto (fun x : ℝ => -x) (𝓝 (-φ)) (𝓝 φ) := by
          simpa using continuous_neg.continuousAt.tendsto (x := -φ)
        have hh := ht.eventually hmax
        change ∀ᶠ x in 𝓝 (-φ), F x ≤ F (-φ)
        rw [hEven]
        exact hh.mono fun x hx => by simpa only [hEven] using hx
      · simpa only [hEven] using hgt
    · exact hPositive θ m hθ hpositive hm hc (by simpa only [hF.deriv] using hF)
        (by rw [hF.deriv]; nlinarith)
  refine ⟨?_, hAmp, hFactor, hOrigin, hBound, ?_, hFringe, hOrder,
    accessible lam d hlam hdpos, ?_, hCentral, hFinite, ?_, hLocal, ?_, hShift, ?_, ?_⟩
  · intro θ
    have hc : Continuous (fun y : ℝ =>
        Complex.exp (-Complex.I * ((k * y * Real.sin θ : ℝ) : ℂ))) := by fun_prop
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.union isCompact_Icc)
  · intro θ
    rw [hFactor θ, mul_eq_zero, pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0),
      pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)]
    exact (envelope_zero lam a θ hlam).or (fringe_zero lam d θ hlam)
  · intro θ m _ hm
    rw [hOrder θ m hm, pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0), sinc_zero_iff]
    constructor
    · rintro ⟨n, hn, h⟩
      refine ⟨n, hn, ?_⟩
      have h' := (div_eq_iff hdpos.ne').mp h
      apply (div_eq_iff hdpos.ne').mpr
      nlinarith [Real.pi_pos]
    · rintro ⟨n, hn, h⟩
      refine ⟨n, hn, ?_⟩
      apply (div_eq_iff hdpos.ne').mpr
      have h' := (div_eq_iff hdpos.ne').mp h
      nlinarith [Real.pi_pos]
  · intro hla
    have hAccessible : ∀ m : ℤ, |(m : ℝ)| < d / a → |(m : ℝ)| * lam ≤ d := by
      intro m hm
      have hm' := (lt_div_iff₀ ha).mp hm
      nlinarith [abs_nonneg (m : ℝ)]
    refine ⟨hAccessible, ?_⟩
    have heq : centralOrders = {m : ℤ | |(m : ℝ)| < d / a} := by
      ext m
      exact (hCentral m).trans ⟨And.left, fun hm => ⟨hm, hAccessible m hm⟩⟩
    rw [heq]
    exact central_count (d / a) (div_pos hdpos ha)
  · intro θ m hθ hm hc
    constructor
    · intro hmax
      by_contra hn
      obtain ⟨hderiv, hsign, _⟩ := hShift θ m hθ hn hm hc
      have hz := hmax.deriv_eq_zero
      rw [hz] at hderiv
      rw [← hderiv, mul_zero] at hsign
      exact (lt_irrefl 0) hsign
    · intro hmzero
      subst m
      have hs : Real.sin θ = 0 := by simpa [hdpos.ne'] using hm
      have hθzero : θ = 0 := by
        have hθ' : -(Real.pi / 2) < θ ∧ θ < Real.pi / 2 := hθ
        apply (Real.sin_eq_zero_iff_of_lt_of_lt (by
          linarith [hθ'.1, Real.pi_pos]) (by
          linarith [hθ'.2, Real.pi_pos])).mp hs
      simpa [hθzero] using hLocal
  · intro θ m hθ hm hc he
    have hβ : β θ ≠ 0 := by
      dsimp [β]
      apply div_ne_zero _ hlam.ne'
      apply mul_ne_zero (mul_ne_zero Real.pi_ne_zero ha.ne')
      intro hs
      simp [hs] at hc
      linarith
    have hE : DifferentiableAt ℝ E θ := envelope_differentiable lam a θ hβ
    have hg : G = fun t : ℝ => Real.cos ((Real.pi * d / lam) * Real.sin t) ^ 2 := by
      ext t
      dsimp [G, δ]
      congr 2
      ring
    have hG : HasDerivAt G 0 θ := by
      rw [hg]
      apply fringe_derivative
      simpa only [hg] using (hFringe θ).mpr ⟨m, hm⟩
    have hF : HasDerivAt F (deriv E θ) θ := by
      have hf : F = fun t => E t * G t := funext hFactor
      rw [hf]
      simpa [(hFringe θ).mpr ⟨m, hm⟩] using! hE.hasDerivAt.mul hG
    rw [hF.deriv, he]
  · intro L hL
    refine ⟨screen_limit L hL, ?_, ?_⟩
    · intro m
      constructor
      · field_simp
      · push_cast
        ring
    · intro y
      have h : Real.pi * d * (y / L) / lam =
          2 * Real.pi * d * (y / L) / lam / 2 := by ring
      rw [h]
      have hfringe : Real.cos (2 * Real.pi * d * (y / L) / lam / 2) ^ 2 = 1 ↔
          ∃ m : ℤ, d * (y / L) = (m : ℝ) * lam := by
        rw [cos_sq_one_iff]
        constructor <;> rintro ⟨m, hm⟩ <;> refine ⟨m, ?_⟩
        · have h' := (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).mp hm
          have h'' := (div_eq_iff hlam.ne').mp h'
          nlinarith [Real.pi_pos]
        · field_simp
          have hmy : d * y = (m : ℝ) * lam * L := by
            exact (div_eq_iff hL.ne').mp (by simpa only [← mul_div_assoc] using hm)
          nlinarith [congrArg (fun z : ℝ => Real.pi * z) hmy]
      rw [hfringe]
      constructor <;> rintro ⟨m, hm⟩ <;> refine ⟨m, ?_⟩
      · apply (eq_div_iff hdpos.ne').mpr
        have h' : d * y = (m : ℝ) * lam * L := by
          have := (div_eq_iff hL.ne').mp (by simpa only [← mul_div_assoc] using hm)
          exact this
        nlinarith
      · rw [hm]
        field_simp

end PhyslibExt.Physics
