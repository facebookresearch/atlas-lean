/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Lorentzian evaluation on the Ott–Antonsen manifold

For `β` bounded by `1` and continuous on the closed lower half-plane and holomorphic on the
open lower half-plane, the integral of `β` against the Lorentzian (Cauchy) density of location
`ω₀` and scale `Δ > 0` equals the value `β (ω₀ - Δ * I)` at the pole in the lower half-plane.

The proof subtracts the pole: with `H(z) = (β(z) - β(ω₀ - iΔ)) g_L(z)`, Cauchy–Goursat on
the rectangle `[-R, R] × [-R, 0]` relates the integral of `H` over `[-R, R]` to the other three
sides, and those vanish as `R → ∞` since `H` is `O(1/|z|²)`, so `∫ H = 0` and the claim follows
from `∫ g_L = 1`.

## References

* E. Ott and T. M. Antonsen, "Low dimensional behavior of large systems of globally
  coupled oscillators", Chaos 18 (2008) 037113, Eqs. (4)–(10), (13)–(14), Sections III and IV.b
  (arXiv:0806.0004).
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace WantedExt.Biology.Neuroscience.OttAntonsenWanted

open Complex Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The pole `ω₀ - Δ * I` in the lower half-plane. -/
private noncomputable def poleLower (ω₀ : ℝ) (Δ : ℝ≥0) : ℂ := ↑ω₀ - ↑(Δ : ℝ) * I

/-- The pole `ω₀ + Δ * I` in the upper half-plane. -/
private noncomputable def poleUpper (ω₀ : ℝ) (Δ : ℝ≥0) : ℂ := ↑ω₀ + ↑(Δ : ℝ) * I

private theorem poleLower_im (ω₀ : ℝ) (Δ : ℝ≥0) : (poleLower ω₀ Δ).im = -(Δ : ℝ) := by
  simp [poleLower]

private theorem poleUpper_im (ω₀ : ℝ) (Δ : ℝ≥0) : (poleUpper ω₀ Δ).im = (Δ : ℝ) := by
  simp [poleUpper]

private theorem poleLower_re (ω₀ : ℝ) (Δ : ℝ≥0) : (poleLower ω₀ Δ).re = ω₀ := by
  simp [poleLower]

private theorem poleUpper_re (ω₀ : ℝ) (Δ : ℝ≥0) : (poleUpper ω₀ Δ).re = ω₀ := by
  simp [poleUpper]

/-- The Lorentzian denominator factors over the two poles. -/
private theorem factored_eq (ω₀ : ℝ) (Δ : ℝ≥0) (z : ℂ) :
    (z - poleLower ω₀ Δ) * (z - poleUpper ω₀ Δ) = (z - ↑ω₀) ^ 2 + ↑(Δ : ℝ) ^ 2 := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [poleLower, poleUpper]
  linear_combination (-(↑(Δ : ℝ)) ^ 2) * hI

/-- The regular factor `(Δ/π) / (z - poleUpper)`. -/
private noncomputable def regFactor (ω₀ : ℝ) (Δ : ℝ≥0) (z : ℂ) : ℂ :=
  ↑((Δ : ℝ) / Real.pi) / (z - poleUpper ω₀ Δ)

/-- The regular factor is continuous on the closed lower half-plane. -/
private theorem regFactor_continuousOn (ω₀ : ℝ) (Δ : ℝ≥0) (hΔ : 0 < Δ) :
    ContinuousOn (regFactor ω₀ Δ) {w | w.im ≤ 0} := by
  have hδ : 0 < (Δ : ℝ) := by exact_mod_cast hΔ
  unfold regFactor
  refine ContinuousOn.div continuousOn_const
    (continuousOn_id.sub continuousOn_const) ?_
  intro z hz
  simp only [Set.mem_ofPred_eq] at hz
  have him : (z - poleUpper ω₀ Δ).im < 0 := by
    have h : (z - poleUpper ω₀ Δ).im = z.im - (Δ : ℝ) := by simp [poleUpper_im]
    linarith
  intro h0
  rw [h0, Complex.zero_im] at him
  linarith

/-- The regular factor is differentiable on the open lower half-plane. -/
private theorem regFactor_differentiableAt (ω₀ : ℝ) (Δ : ℝ≥0) (hΔ : 0 < Δ) (z : ℂ)
    (hz : z.im < 0) : DifferentiableAt ℂ (regFactor ω₀ Δ) z := by
  have hδ : 0 < (Δ : ℝ) := by exact_mod_cast hΔ
  have hne : z - poleUpper ω₀ Δ ≠ 0 := by
    have him : (z - poleUpper ω₀ Δ).im < 0 := by
      have h : (z - poleUpper ω₀ Δ).im = z.im - (Δ : ℝ) := by simp [poleUpper_im]
      linarith
    intro h0
    rw [h0, Complex.zero_im] at him
    linarith
  unfold regFactor
  exact (differentiableAt_const _).div (differentiableAt_id.sub_const _) hne

/-- The pole-subtracted integrand: the divided difference times the regular factor. -/
private noncomputable def lorentzDiff (ω₀ : ℝ) (Δ : ℝ≥0) (β : ℂ → ℂ) (z : ℂ) : ℂ :=
  dslope β (poleLower ω₀ Δ) z * regFactor ω₀ Δ z

/-- The pole-subtracted integrand is continuous on the closed lower half-plane. -/
private theorem lorentzDiff_continuousOn (ω₀ : ℝ) (Δ : ℝ≥0) (hΔ : 0 < Δ) (β : ℂ → ℂ)
    (hβc : ContinuousOn β {w | w.im ≤ 0})
    (hβd : DifferentiableOn ℂ β {w | w.im < 0}) :
    ContinuousOn (lorentzDiff ω₀ Δ β) {w | w.im ≤ 0} := by
  have hδ : 0 < (Δ : ℝ) := by exact_mod_cast hΔ
  have hmem : poleLower ω₀ Δ ∈ {w : ℂ | w.im < 0} := by
    simp only [Set.mem_ofPred_eq, poleLower_im]
    linarith
  have hnhds : {w : ℂ | w.im < 0} ∈ 𝓝 (poleLower ω₀ Δ) :=
    (Complex.continuous_im.isOpen_preimage _ isOpen_Iio).mem_nhds hmem
  have hsub : {w : ℂ | w.im < 0} ⊆ {w : ℂ | w.im ≤ 0} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact le_of_lt hx
  have hnhds' : {w : ℂ | w.im ≤ 0} ∈ 𝓝 (poleLower ω₀ Δ) := mem_of_superset hnhds hsub
  have hβdiff : DifferentiableAt ℂ β (poleLower ω₀ Δ) := hβd.differentiableAt hnhds
  have hdslope : ContinuousOn (dslope β (poleLower ω₀ Δ)) {w | w.im ≤ 0} :=
    (continuousOn_dslope hnhds').mpr ⟨hβc, hβdiff⟩
  unfold lorentzDiff
  exact hdslope.mul (regFactor_continuousOn ω₀ Δ hΔ)

/-- Away from the lower pole, `lorentzDiff` is differentiable in the open lower half-plane. -/
private theorem lorentzDiff_differentiableAt (ω₀ : ℝ) (Δ : ℝ≥0) (hΔ : 0 < Δ)
    (β : ℂ → ℂ) (hβd : DifferentiableOn ℂ β {w | w.im < 0}) (z : ℂ) (hz : z.im < 0)
    (hne : z ≠ poleLower ω₀ Δ) : DifferentiableAt ℂ (lorentzDiff ω₀ Δ β) z := by
  have hmem : z ∈ {w : ℂ | w.im < 0} := hz
  have hβz : DifferentiableAt ℂ β z :=
    hβd.differentiableAt
      ((Complex.continuous_im.isOpen_preimage _ isOpen_Iio).mem_nhds hmem)
  have hdslope : DifferentiableAt ℂ (dslope β (poleLower ω₀ Δ)) z :=
    (differentiableAt_dslope_of_ne hne).mpr hβz
  unfold lorentzDiff
  exact hdslope.mul (regFactor_differentiableAt ω₀ Δ hΔ z hz)

/-- Norm bound for the divided difference off the pole. -/
private theorem dslope_norm_le (ω₀ : ℝ) (Δ : ℝ≥0) (β : ℂ → ℂ)
    (hβ1 : ∀ w : ℂ, w.im ≤ 0 → ‖β w‖ ≤ 1) (z : ℂ) (hz : z.im ≤ 0)
    (hne : z ≠ poleLower ω₀ Δ) :
    ‖dslope β (poleLower ω₀ Δ) z‖ ≤ 2 / ‖z - poleLower ω₀ Δ‖ := by
  have h1 : ‖β z‖ ≤ 1 := hβ1 z hz
  have h2 : ‖β (poleLower ω₀ Δ)‖ ≤ 1 := by
    apply hβ1
    rw [poleLower_im]
    exact neg_nonpos.mpr (NNReal.coe_nonneg Δ)
  have hsub : ‖β z - β (poleLower ω₀ Δ)‖ ≤ 2 := by
    calc ‖β z - β (poleLower ω₀ Δ)‖ ≤ ‖β z‖ + ‖β (poleLower ω₀ Δ)‖ :=
          norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ = 2 := by norm_num
  rw [dslope_of_ne β hne, slope_def_module, norm_smul, norm_inv]
  have hnonneg : 0 ≤ ‖z - poleLower ω₀ Δ‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  calc ‖z - poleLower ω₀ Δ‖⁻¹ * ‖β z - β (poleLower ω₀ Δ)‖
      ≤ ‖z - poleLower ω₀ Δ‖⁻¹ * 2 := mul_le_mul_of_nonneg_left hsub hnonneg
    _ = 2 / ‖z - poleLower ω₀ Δ‖ := by rw [div_eq_mul_inv, mul_comm]

/-- Norm bound for the regular factor. -/
private theorem regFactor_norm_le (ω₀ : ℝ) (Δ : ℝ≥0) (z : ℂ) :
    ‖regFactor ω₀ Δ z‖ ≤ ((Δ : ℝ) / Real.pi) / ‖z - poleUpper ω₀ Δ‖ := by
  have hnn : 0 ≤ (Δ : ℝ) / Real.pi := div_nonneg (NNReal.coe_nonneg Δ) Real.pi_pos.le
  unfold regFactor
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]

/-- Combined `O(1/|z|²)` bound for the pole-subtracted integrand. -/
private theorem lorentzDiff_norm_le (ω₀ : ℝ) (Δ : ℝ≥0) (β : ℂ → ℂ)
    (hβ1 : ∀ w : ℂ, w.im ≤ 0 → ‖β w‖ ≤ 1) (z : ℂ) (hz : z.im ≤ 0)
    (hne : z ≠ poleLower ω₀ Δ) :
    ‖lorentzDiff ω₀ Δ β z‖
      ≤ 2 * ((Δ : ℝ) / Real.pi) / (‖z - poleLower ω₀ Δ‖ * ‖z - poleUpper ω₀ Δ‖) := by
  have hE := dslope_norm_le ω₀ Δ β hβ1 z hz hne
  have hK := regFactor_norm_le ω₀ Δ z
  have hnn : 0 ≤ 2 / ‖z - poleLower ω₀ Δ‖ := div_nonneg zero_le_two (norm_nonneg _)
  unfold lorentzDiff
  calc ‖dslope β (poleLower ω₀ Δ) z * regFactor ω₀ Δ z‖
      ≤ ‖dslope β (poleLower ω₀ Δ) z‖ * ‖regFactor ω₀ Δ z‖ := norm_mul_le _ _
    _ ≤ (2 / ‖z - poleLower ω₀ Δ‖) * (((Δ : ℝ) / Real.pi) / ‖z - poleUpper ω₀ Δ‖) :=
        mul_le_mul hE hK (norm_nonneg _) hnn
    _ = _ := by rw [div_mul_div_comm]

/-- On the line `Im z = -R` with `R > Δ`, both pole distances are at least `R - Δ`. -/
private theorem pole_dist_bottom (ω₀ : ℝ) (Δ : ℝ≥0) (R x : ℝ) (hR : (Δ : ℝ) < R) :
    R - (Δ : ℝ) ≤ ‖(↑x - ↑R * I : ℂ) - poleLower ω₀ Δ‖ ∧
    R - (Δ : ℝ) ≤ ‖(↑x - ↑R * I : ℂ) - poleUpper ω₀ Δ‖ := by
  have h1 : ((↑x - ↑R * I : ℂ) - poleLower ω₀ Δ).im = -(R - (Δ : ℝ)) := by
    simp [poleLower_im]
    ring
  have h1' : R - (Δ : ℝ) ≤ ‖(↑x - ↑R * I : ℂ) - poleLower ω₀ Δ‖ := by
    have h := Complex.abs_im_le_norm ((↑x - ↑R * I : ℂ) - poleLower ω₀ Δ)
    rw [h1, abs_neg, abs_of_pos (by linarith : 0 < R - (Δ : ℝ))] at h
    exact h
  have h2 : ((↑x - ↑R * I : ℂ) - poleUpper ω₀ Δ).im = -(R + (Δ : ℝ)) := by
    simp [poleUpper_im]
    ring
  have h2' : R - (Δ : ℝ) ≤ ‖(↑x - ↑R * I : ℂ) - poleUpper ω₀ Δ‖ := by
    have hnn : 0 ≤ (Δ : ℝ) := NNReal.coe_nonneg Δ
    have h := Complex.abs_im_le_norm ((↑x - ↑R * I : ℂ) - poleUpper ω₀ Δ)
    rw [h2, abs_neg, abs_of_pos (by linarith : 0 < R + (Δ : ℝ))] at h
    linarith
  exact ⟨h1', h2'⟩

/-- On the lines `Re z = ±R` with `R > |ω₀|`, both pole distances are at least `R - |ω₀|`. -/
private theorem pole_dist_side (ω₀ : ℝ) (Δ : ℝ≥0) (R s y : ℝ) (hR : |ω₀| < R)
    (hs : s = R ∨ s = -R) :
    R - |ω₀| ≤ ‖(↑s + ↑y * I : ℂ) - poleLower ω₀ Δ‖ ∧
    R - |ω₀| ≤ ‖(↑s + ↑y * I : ℂ) - poleUpper ω₀ Δ‖ := by
  have hR0 : 0 < R := lt_of_le_of_lt (abs_nonneg ω₀) hR
  have hreL : ((↑s + ↑y * I : ℂ) - poleLower ω₀ Δ).re = s - ω₀ := by
    simp [Complex.sub_re, Complex.add_re, poleLower_re]
  have hreU : ((↑s + ↑y * I : ℂ) - poleUpper ω₀ Δ).re = s - ω₀ := by
    simp [Complex.sub_re, Complex.add_re, poleUpper_re]
  have habs : R - |ω₀| ≤ |s - ω₀| := by
    rcases hs with hs | hs
    · rw [hs]
      have h := norm_sub_norm_le R ω₀
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR0] at h
      exact h
    · rw [hs]
      have h := norm_sub_norm_le R (-ω₀)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
        abs_of_pos hR0] at h
      have e : (-R - ω₀ : ℝ) = -(R - -ω₀) := by ring
      rw [e, abs_neg]
      exact h
  constructor
  · calc R - |ω₀| ≤ |s - ω₀| := habs
      _ = |(((↑s + ↑y * I : ℂ) - poleLower ω₀ Δ).re)| := by rw [hreL]
      _ ≤ ‖(↑s + ↑y * I : ℂ) - poleLower ω₀ Δ‖ := Complex.abs_re_le_norm _
  · calc R - |ω₀| ≤ |s - ω₀| := habs
      _ = |(((↑s + ↑y * I : ℂ) - poleUpper ω₀ Δ).re)| := by rw [hreU]
      _ ≤ ‖(↑s + ↑y * I : ℂ) - poleUpper ω₀ Δ‖ := Complex.abs_re_le_norm _

/-- A rational bound of the form `K * R / (R - c)^2` tends to `0` at infinity. -/
private theorem tendsto_rational_atTop (K c : ℝ) (hK : 0 ≤ K) (hc : 0 ≤ c) :
    Tendsto (fun R : ℝ => K * R / (R - c) ^ 2) atTop (𝓝 0) := by
  have hlim : Tendsto (fun R : ℝ => 4 * K / R) atTop (𝓝 0) := by
    have e : (fun R : ℝ => 4 * K / R) = fun R => (4 * K) * R⁻¹ := by
      funext R
      rw [div_eq_mul_inv]
    rw [e]
    simpa using tendsto_inv_atTop_zero.const_mul (4 * K)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop c] with R hR
    have hR0 : 0 < R := by linarith
    positivity
  · filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * c)] with R hR0' hR
    have hR0 : 0 < R := hR0'
    have hd : 0 < R - c := by linarith
    have hsq1 : 0 < (R - c) ^ 2 := pow_pos hd 2
    rw [div_le_div_iff₀ hsq1 hR0]
    have hfac : 0 ≤ K * ((R - 2 * c) * (3 * R - 2 * c)) :=
      mul_nonneg hK (mul_nonneg (by linarith) (by linarith))
    have e : 4 * K * (R - c) ^ 2 - K * R * R
        = K * ((R - 2 * c) * (3 * R - 2 * c)) := by ring
    linarith

/-- The bottom side of the rectangle is small uniformly for large `R`. -/
private theorem bottom_norm_le (ω₀ : ℝ) (Δ : ℝ≥0) (hΔ : 0 < Δ) (β : ℂ → ℂ)
    (hβ1 : ∀ w : ℂ, w.im ≤ 0 → ‖β w‖ ≤ 1) (R : ℝ) (hR : (Δ : ℝ) < R) :
    ‖∫ x : ℝ in -R..R, lorentzDiff ω₀ Δ β (↑x - ↑R * I)‖
      ≤ 2 * R * (2 * ((Δ : ℝ) / Real.pi) / (R - (Δ : ℝ)) ^ 2) := by
  have hδ : 0 < (Δ : ℝ) := by exact_mod_cast hΔ
  have hnum : 0 ≤ 2 * ((Δ : ℝ) / Real.pi) := by positivity
  have hC : ∀ x ∈ Set.uIoc (-R) R,
      ‖lorentzDiff ω₀ Δ β (↑x - ↑R * I)‖ ≤ 2 * ((Δ : ℝ) / Real.pi) / (R - (Δ : ℝ)) ^ 2 := by
    intro x _
    have him : (↑x - ↑R * I : ℂ).im ≤ 0 := by
      have e : (↑x - ↑R * I : ℂ).im = -R := by simp
      linarith
    have hd := pole_dist_bottom ω₀ Δ R x hR
    have hpos : 0 < R - (Δ : ℝ) := by linarith
    have hne : (↑x - ↑R * I : ℂ) ≠ poleLower ω₀ Δ := by
      intro hcon
      rw [hcon, sub_self, norm_zero] at hd
      linarith [hd.1]
    have hH := lorentzDiff_norm_le ω₀ Δ β hβ1 _ him hne
    have hden : (R - (Δ : ℝ)) ^ 2
        ≤ ‖(↑x - ↑R * I : ℂ) - poleLower ω₀ Δ‖ * ‖(↑x - ↑R * I : ℂ) - poleUpper ω₀ Δ‖ := by
      rw [pow_two]
      exact mul_le_mul hd.1 hd.2 hpos.le (norm_nonneg _)
    calc ‖lorentzDiff ω₀ Δ β (↑x - ↑R * I)‖
        ≤ 2 * ((Δ : ℝ) / Real.pi)
          / (‖(↑x - ↑R * I : ℂ) - poleLower ω₀ Δ‖ * ‖(↑x - ↑R * I : ℂ) - poleUpper ω₀ Δ‖) := hH
      _ ≤ 2 * ((Δ : ℝ) / Real.pi) / (R - (Δ : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_left hnum (pow_pos hpos 2) hden
  calc ‖∫ x : ℝ in -R..R, lorentzDiff ω₀ Δ β (↑x - ↑R * I)‖
      ≤ (2 * ((Δ : ℝ) / Real.pi) / (R - (Δ : ℝ)) ^ 2) * |R - -R| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hC
    _ = 2 * R * (2 * ((Δ : ℝ) / Real.pi) / (R - (Δ : ℝ)) ^ 2) := by
        have hR0 : 0 < R := by linarith
        rw [(by ring : R - -R = 2 * R), abs_of_pos (by linarith : 0 < 2 * R)]
        ring

/-- The vertical sides of the rectangle are small uniformly for large `R`. -/
private theorem side_norm_le (ω₀ : ℝ) (Δ : ℝ≥0) (hΔ : 0 < Δ) (β : ℂ → ℂ)
    (hβ1 : ∀ w : ℂ, w.im ≤ 0 → ‖β w‖ ≤ 1) (R s : ℝ) (hR : |ω₀| < R)
    (hs : s = R ∨ s = -R) :
    ‖∫ y : ℝ in (0 : ℝ)..-R, lorentzDiff ω₀ Δ β (↑s + ↑y * I)‖
      ≤ R * (2 * ((Δ : ℝ) / Real.pi) / (R - |ω₀|) ^ 2) := by
  have hδ : 0 < (Δ : ℝ) := by exact_mod_cast hΔ
  have hR0 : 0 < R := lt_of_le_of_lt (abs_nonneg ω₀) hR
  have hnum : 0 ≤ 2 * ((Δ : ℝ) / Real.pi) := by positivity
  have hC : ∀ y ∈ Set.uIoc 0 (-R),
      ‖lorentzDiff ω₀ Δ β (↑s + ↑y * I)‖ ≤ 2 * ((Δ : ℝ) / Real.pi) / (R - |ω₀|) ^ 2 := by
    intro y hy
    have hy0 : y ≤ 0 := by
      rw [Set.mem_uIoc] at hy
      rcases hy with ⟨_, h⟩ | ⟨_, h⟩
      · linarith
      · exact h
    have him : (↑s + ↑y * I : ℂ).im ≤ 0 := by
      have e : (↑s + ↑y * I : ℂ).im = y := by simp
      linarith
    have hd := pole_dist_side ω₀ Δ R s y hR hs
    have hpos : 0 < R - |ω₀| := by linarith
    have hne : (↑s + ↑y * I : ℂ) ≠ poleLower ω₀ Δ := by
      intro hcon
      rw [hcon, sub_self, norm_zero] at hd
      linarith [hd.1]
    have hH := lorentzDiff_norm_le ω₀ Δ β hβ1 _ him hne
    have hden : (R - |ω₀|) ^ 2
        ≤ ‖(↑s + ↑y * I : ℂ) - poleLower ω₀ Δ‖ * ‖(↑s + ↑y * I : ℂ) - poleUpper ω₀ Δ‖ := by
      rw [pow_two]
      exact mul_le_mul hd.1 hd.2 hpos.le (norm_nonneg _)
    calc ‖lorentzDiff ω₀ Δ β (↑s + ↑y * I)‖
        ≤ 2 * ((Δ : ℝ) / Real.pi)
          / (‖(↑s + ↑y * I : ℂ) - poleLower ω₀ Δ‖ * ‖(↑s + ↑y * I : ℂ) - poleUpper ω₀ Δ‖) := hH
      _ ≤ 2 * ((Δ : ℝ) / Real.pi) / (R - |ω₀|) ^ 2 :=
          div_le_div_of_nonneg_left hnum (pow_pos hpos 2) hden
  calc ‖∫ y : ℝ in (0 : ℝ)..-R, lorentzDiff ω₀ Δ β (↑s + ↑y * I)‖
      ≤ (2 * ((Δ : ℝ) / Real.pi) / (R - |ω₀|) ^ 2) * |-R - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hC
    _ = R * (2 * ((Δ : ℝ) / Real.pi) / (R - |ω₀|) ^ 2) := by
        rw [(by ring : -R - 0 = -R), abs_neg, abs_of_pos hR0]
        ring

/-- On the real line, `H` is bounded by twice the Cauchy density. -/
private theorem lorentzDiff_real_norm_le (ω₀ : ℝ) (Δ : ℝ≥0) (hΔ : 0 < Δ) (β : ℂ → ℂ)
    (hβ1 : ∀ w : ℂ, w.im ≤ 0 → ‖β w‖ ≤ 1) (x : ℝ) :
    ‖lorentzDiff ω₀ Δ β x‖ ≤ 2 * cauchyPDFReal ω₀ Δ x := by
  have hδ : 0 < (Δ : ℝ) := by exact_mod_cast hΔ
  have him : (x : ℂ).im ≤ 0 := by simp
  have hne : (x : ℂ) ≠ poleLower ω₀ Δ := by
    intro hcon
    have hcon' := congrArg Complex.im hcon
    rw [Complex.ofReal_im, poleLower_im] at hcon'
    linarith
  have hH := lorentzDiff_norm_le ω₀ Δ β hβ1 _ him hne
  have hprod : ‖(x : ℂ) - poleLower ω₀ Δ‖ * ‖(x : ℂ) - poleUpper ω₀ Δ‖
      = (x - ω₀) ^ 2 + (Δ : ℝ) ^ 2 := by
    have hfact := factored_eq ω₀ Δ (x : ℂ)
    have hnorm : ‖((x : ℂ) - poleLower ω₀ Δ) * ((x : ℂ) - poleUpper ω₀ Δ)‖
        = (x - ω₀) ^ 2 + (Δ : ℝ) ^ 2 := by
      have e : ((x : ℂ) - ↑ω₀) ^ 2 + ↑(Δ : ℝ) ^ 2
          = ↑((x - ω₀) ^ 2 + (Δ : ℝ) ^ 2) := by
        simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_sub]
      rw [hfact, e, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < (x - ω₀) ^ 2 + (Δ : ℝ) ^ 2)]
    rw [norm_mul] at hnorm
    exact hnorm
  rw [hprod] at hH
  rw [cauchyPDFReal_def]
  have e : 2 * ((Δ : ℝ) / Real.pi) / ((x - ω₀) ^ 2 + (Δ : ℝ) ^ 2)
      = 2 * (Real.pi⁻¹ * (Δ : ℝ) * ((x - ω₀) ^ 2 + (Δ : ℝ) ^ 2)⁻¹) := by
    simp only [div_eq_mul_inv]
    ring
  rw [← e]
  exact hH

/-- The pole-subtracted integrand is integrable on the real line. -/
private theorem lorentzDiff_integrable (ω₀ : ℝ) (Δ : ℝ≥0) (hΔ : 0 < Δ) (β : ℂ → ℂ)
    (hβ1 : ∀ w : ℂ, w.im ≤ 0 → ‖β w‖ ≤ 1)
    (hβc : ContinuousOn β {w | w.im ≤ 0})
    (hβd : DifferentiableOn ℂ β {w | w.im < 0}) :
    Integrable (fun x : ℝ => lorentzDiff ω₀ Δ β x) := by
  have hHc := lorentzDiff_continuousOn ω₀ Δ hΔ β hβc hβd
  have hcont : Continuous (fun x : ℝ => lorentzDiff ω₀ Δ β x) := by
    have hcomp : ContinuousOn (lorentzDiff ω₀ Δ β ∘ ((↑) : ℝ → ℂ)) Set.univ :=
      hHc.comp Complex.continuous_ofReal.continuousOn (fun x _ => by simp)
    simpa [Function.comp_def] using continuousOn_univ.mp hcomp
  have hbound : Integrable (fun x : ℝ => 2 * cauchyPDFReal ω₀ Δ x) :=
    (integrable_cauchyPDFReal ω₀).const_mul 2
  exact hbound.mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun x => lorentzDiff_real_norm_le ω₀ Δ hΔ β hβ1 x)

/-- The top side tends to the full integral over `ℝ`. -/
private theorem top_tendsto (ω₀ : ℝ) (Δ : ℝ≥0) (hΔ : 0 < Δ) (β : ℂ → ℂ)
    (hβ1 : ∀ w : ℂ, w.im ≤ 0 → ‖β w‖ ≤ 1)
    (hβc : ContinuousOn β {w | w.im ≤ 0})
    (hβd : DifferentiableOn ℂ β {w | w.im < 0}) :
    Tendsto (fun R : ℝ => ∫ x : ℝ in -R..R, lorentzDiff ω₀ Δ β x) atTop
      (𝓝 (∫ x : ℝ, lorentzDiff ω₀ Δ β x)) := by
  have hI := lorentzDiff_integrable ω₀ Δ hΔ β hβ1 hβc hβd
  have ha : Tendsto (fun R : ℝ => -R) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_id
  have hb : Tendsto (fun R : ℝ => R) atTop atTop := tendsto_id
  exact intervalIntegral_tendsto_integral hI ha hb

/-- The bottom side tends to zero. -/
private theorem bottom_tendsto (ω₀ : ℝ) (Δ : ℝ≥0) (hΔ : 0 < Δ) (β : ℂ → ℂ)
    (hβ1 : ∀ w : ℂ, w.im ≤ 0 → ‖β w‖ ≤ 1) :
    Tendsto (fun R : ℝ => ∫ x : ℝ in -R..R, lorentzDiff ω₀ Δ β (↑x - ↑R * I))
      atTop (𝓝 0) := by
  have hδ : 0 < (Δ : ℝ) := by exact_mod_cast hΔ
  refine squeeze_zero_norm'
    (a := fun R : ℝ => 2 * R * (2 * ((Δ : ℝ) / Real.pi) / (R - (Δ : ℝ)) ^ 2)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (Δ : ℝ)] with R hR
    exact bottom_norm_le ω₀ Δ hΔ β hβ1 R hR
  · have hK : 0 ≤ 2 * (2 * ((Δ : ℝ) / Real.pi)) := by positivity
    have hrat := tendsto_rational_atTop (2 * (2 * ((Δ : ℝ) / Real.pi))) (Δ : ℝ) hK
      (NNReal.coe_nonneg Δ)
    refine Filter.Tendsto.congr' ?_ hrat
    filter_upwards with R
    ring

/-- Each vertical side tends to zero. -/
private theorem side_tendsto (ω₀ : ℝ) (Δ : ℝ≥0) (hΔ : 0 < Δ) (β : ℂ → ℂ)
    (hβ1 : ∀ w : ℂ, w.im ≤ 0 → ‖β w‖ ≤ 1) (s : ℝ → ℝ)
    (hs : ∀ R, s R = R ∨ s R = -R) :
    Tendsto (fun R : ℝ => ∫ y : ℝ in (0 : ℝ)..-R, lorentzDiff ω₀ Δ β (↑(s R) + ↑y * I))
      atTop (𝓝 0) := by
  have hδ : 0 < (Δ : ℝ) := by exact_mod_cast hΔ
  refine squeeze_zero_norm'
    (a := fun R : ℝ => R * (2 * ((Δ : ℝ) / Real.pi) / (R - |ω₀|) ^ 2)) ?_ ?_
  · filter_upwards [eventually_gt_atTop |ω₀|] with R hR
    exact side_norm_le ω₀ Δ hΔ β hβ1 R (s R) hR (hs R)
  · have hK : 0 ≤ 2 * ((Δ : ℝ) / Real.pi) := by positivity
    have hrat := tendsto_rational_atTop (2 * ((Δ : ℝ) / Real.pi)) |ω₀| hK (abs_nonneg ω₀)
    refine Filter.Tendsto.congr' ?_ hrat
    filter_upwards with R
    ring

/-- Cauchy–Goursat on the rectangle `[-R, R] × [-R, 0]`: the four sides sum to zero. -/
private theorem rect_eq (ω₀ : ℝ) (Δ : ℝ≥0) (hΔ : 0 < Δ) (β : ℂ → ℂ)
    (hβc : ContinuousOn β {w | w.im ≤ 0})
    (hβd : DifferentiableOn ℂ β {w | w.im < 0}) (R : ℝ) (hR : 0 < R) :
    (∫ x : ℝ in -R..R, lorentzDiff ω₀ Δ β x)
      - (∫ x : ℝ in -R..R, lorentzDiff ω₀ Δ β (↑x - ↑R * I))
      + I • (∫ y : ℝ in (0 : ℝ)..-R, lorentzDiff ω₀ Δ β (↑R + ↑y * I))
      - I • (∫ y : ℝ in (0 : ℝ)..-R, lorentzDiff ω₀ Δ β (↑(-R) + ↑y * I)) = 0 := by
  have hδ : 0 < (Δ : ℝ) := by exact_mod_cast hΔ
  have hHc := lorentzDiff_continuousOn ω₀ Δ hΔ β hβc hβd
  set z : ℂ := ((-R : ℝ) : ℂ) with hzdef
  set w : ℂ := ((R : ℝ) : ℂ) - ↑R * I with hwdef
  have hzre : z.re = -R := by simp [hzdef]
  have hzim : z.im = 0 := by simp [hzdef]
  have hwre : w.re = R := by simp [hwdef, Complex.sub_re]
  have hwim : w.im = -R := by simp [hwdef, Complex.sub_im]
  have hsub : Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im ⊆ {w | w.im ≤ 0} := by
    intro p hp
    rw [hzre, hzim, hwre, hwim, Complex.mem_reProdIm] at hp
    simp only [Set.mem_ofPred_eq]
    obtain ⟨-, hp2⟩ := hp
    rw [Set.mem_uIcc] at hp2
    rcases hp2 with ⟨-, h⟩ | ⟨-, h⟩
    · linarith
    · exact h
  have hHc' : ContinuousOn (lorentzDiff ω₀ Δ β)
      (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) :=
    hHc.mono hsub
  have h1 : -R ≤ R := by linarith
  have h2 : -R ≤ (0 : ℝ) := by linarith
  have hHd' : ∀ x ∈ Set.Ioo (min z.re w.re) (max z.re w.re)
      ×ℂ Set.Ioo (min z.im w.im) (max z.im w.im) \ {poleLower ω₀ Δ},
      DifferentiableAt ℂ (lorentzDiff ω₀ Δ β) x := by
    intro x hx
    rw [hzre, hzim, hwre, hwim, min_eq_left h1, max_eq_right h1, min_eq_right h2,
      max_eq_left h2] at hx
    rw [Set.mem_sdiff, Complex.mem_reProdIm, Set.mem_singleton_iff] at hx
    obtain ⟨⟨hre, him⟩, hne⟩ := hx
    rw [Set.mem_Ioo] at him
    exact lorentzDiff_differentiableAt ω₀ Δ hΔ β hβd x him.2 hne
  have key := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    (lorentzDiff ω₀ Δ β) z w {poleLower ω₀ Δ} (Set.countable_singleton _) hHc' hHd'
  rw [hzre, hzim, hwre, hwim] at key
  have n1 : ∀ x : ℝ, (↑x + ↑(0 : ℝ) * I : ℂ) = ↑x := fun x => by simp
  have n2 : ∀ x : ℝ, (↑x + ↑(-R) * I : ℂ) = ↑x - ↑R * I := fun x => by
    rw [Complex.ofReal_neg]
    ring
  simp only [n1, n2] at key
  exact key

/-- The integral of the pole-subtracted integrand over `ℝ` vanishes. -/
private theorem integral_lorentzDiff_eq_zero (ω₀ : ℝ) (Δ : ℝ≥0) (hΔ : 0 < Δ)
    (β : ℂ → ℂ) (hβ1 : ∀ w : ℂ, w.im ≤ 0 → ‖β w‖ ≤ 1)
    (hβc : ContinuousOn β {w | w.im ≤ 0})
    (hβd : DifferentiableOn ℂ β {w | w.im < 0}) :
    ∫ x : ℝ, lorentzDiff ω₀ Δ β x = 0 := by
  have htop := top_tendsto ω₀ Δ hΔ β hβ1 hβc hβd
  have hbot := bottom_tendsto ω₀ Δ hΔ β hβ1
  have hsideR := side_tendsto ω₀ Δ hΔ β hβ1 (fun R => R) (fun R => Or.inl rfl)
  have hsideL := side_tendsto ω₀ Δ hΔ β hβ1 (fun R => -R) (fun R => Or.inr rfl)
  have hsideR0 : Tendsto
      (fun R : ℝ => I • ∫ y : ℝ in (0 : ℝ)..-R, lorentzDiff ω₀ Δ β (↑R + ↑y * I))
      atTop (𝓝 (I • 0)) :=
    hsideR.const_smul I
  have hsideL0 : Tendsto
      (fun R : ℝ => I • ∫ y : ℝ in (0 : ℝ)..-R, lorentzDiff ω₀ Δ β (↑(-R) + ↑y * I))
      atTop (𝓝 (I • 0)) :=
    hsideL.const_smul I
  have hlim : Tendsto
      (fun R : ℝ => (∫ x : ℝ in -R..R, lorentzDiff ω₀ Δ β x)
        - (∫ x : ℝ in -R..R, lorentzDiff ω₀ Δ β (↑x - ↑R * I))
        + I • (∫ y : ℝ in (0 : ℝ)..-R, lorentzDiff ω₀ Δ β (↑R + ↑y * I))
        - I • (∫ y : ℝ in (0 : ℝ)..-R, lorentzDiff ω₀ Δ β (↑(-R) + ↑y * I)))
      atTop (𝓝 ((∫ x : ℝ, lorentzDiff ω₀ Δ β x) - 0 + I • 0 - I • 0)) :=
    ((htop.sub hbot).add hsideR0).sub hsideL0
  have hrect : ∀ᶠ R : ℝ in atTop,
      (∫ x : ℝ in -R..R, lorentzDiff ω₀ Δ β x)
        - (∫ x : ℝ in -R..R, lorentzDiff ω₀ Δ β (↑x - ↑R * I))
        + I • (∫ y : ℝ in (0 : ℝ)..-R, lorentzDiff ω₀ Δ β (↑R + ↑y * I))
        - I • (∫ y : ℝ in (0 : ℝ)..-R, lorentzDiff ω₀ Δ β (↑(-R) + ↑y * I)) = 0 := by
    filter_upwards [eventually_gt_atTop 0] with R hR
    exact rect_eq ω₀ Δ hΔ β hβc hβd R hR
  have hzero : Tendsto
      (fun R : ℝ => (∫ x : ℝ in -R..R, lorentzDiff ω₀ Δ β x)
        - (∫ x : ℝ in -R..R, lorentzDiff ω₀ Δ β (↑x - ↑R * I))
        + I • (∫ y : ℝ in (0 : ℝ)..-R, lorentzDiff ω₀ Δ β (↑R + ↑y * I))
        - I • (∫ y : ℝ in (0 : ℝ)..-R, lorentzDiff ω₀ Δ β (↑(-R) + ↑y * I)))
      atTop (𝓝 0) :=
    Filter.Tendsto.congr' (Filter.EventuallyEq.symm hrect) tendsto_const_nhds
  have heq := tendsto_nhds_unique hlim hzero
  simpa using heq

/-- On the real line, `H` is the difference between `β * lorentzian` and its pole value. -/
private theorem lorentzDiff_eq_on_real (ω₀ : ℝ) (Δ : ℝ≥0) (hΔ : 0 < Δ) (β : ℂ → ℂ)
    (x : ℝ) :
    lorentzDiff ω₀ Δ β x
      = (β x - β (poleLower ω₀ Δ)) * (cauchyPDFReal ω₀ Δ x : ℂ) := by
  have hδ : 0 < (Δ : ℝ) := by exact_mod_cast hΔ
  have hne : (x : ℂ) ≠ poleLower ω₀ Δ := by
    intro hcon
    have hcon' := congrArg Complex.im hcon
    rw [Complex.ofReal_im, poleLower_im] at hcon'
    linarith
  have hfact := factored_eq ω₀ Δ (x : ℂ)
  have key : (↑((Δ : ℝ) / Real.pi) : ℂ) / (((x : ℂ) - ↑ω₀) ^ 2 + (↑(Δ : ℝ)) ^ 2)
      = (cauchyPDFReal ω₀ Δ x : ℂ) := by
    rw [cauchyPDFReal_def]
    push_cast
    ring
  have hdiv : ((x : ℂ) - poleLower ω₀ Δ)⁻¹ * (β (x : ℂ) - β (poleLower ω₀ Δ))
      = (β (x : ℂ) - β (poleLower ω₀ Δ)) / ((x : ℂ) - poleLower ω₀ Δ) := by
    rw [div_eq_mul_inv, mul_comm]
  unfold lorentzDiff regFactor
  rw [dslope_of_ne β hne, slope_def_module, smul_eq_mul, hdiv,
    div_mul_div_comm, hfact, mul_div_assoc, key]

/-- **Lorentzian evaluation** (Ott and Antonsen 2008, Section III, the closure at the pole). Let
`ω₀` be real and `Δ > 0`, and let `β` be bounded by `1` and continuous on the closed lower
half-plane and holomorphic on the open lower half-plane. Then
`∫ β(ω) g_L(ω) dω = β(ω₀ - iΔ)`, where `g_L(ω) = Δ / (π ((ω - ω₀)² + Δ²))` is the Lorentzian
(Cauchy) density `cauchyPDFReal ω₀ Δ` of location `ω₀` and scale `Δ`.

Source: Ott and Antonsen (2008), Section III. -/
theorem integral_mul_lorentzian (ω₀ : ℝ) (Δ : ℝ≥0) (hΔ : 0 < Δ) (β : ℂ → ℂ)
    (hβ1 : ∀ w : ℂ, w.im ≤ 0 → ‖β w‖ ≤ 1) (hβc : ContinuousOn β {w | w.im ≤ 0})
    (hβd : DifferentiableOn ℂ β {w | w.im < 0}) :
    ∫ ω : ℝ, β ω * (cauchyPDFReal ω₀ Δ ω : ℂ) = β (ω₀ - (Δ : ℝ) * I) := by
  have hδ : 0 < (Δ : ℝ) := by exact_mod_cast hΔ
  have hΔne : Δ ≠ 0 := hΔ.ne'
  have hH0 := integral_lorentzDiff_eq_zero ω₀ Δ hΔ β hβ1 hβc hβd
  have hHI := lorentzDiff_integrable ω₀ Δ hΔ β hβ1 hβc hβd
  have hcontβ : Continuous (fun x : ℝ => β x) := by
    have hcomp : ContinuousOn (β ∘ ((↑) : ℝ → ℂ)) Set.univ :=
      hβc.comp Complex.continuous_ofReal.continuousOn (fun x _ => by simp)
    simpa [Function.comp_def] using continuousOn_univ.mp hcomp
  have hcontL : Continuous (fun x : ℝ => (cauchyPDFReal ω₀ Δ x : ℂ)) := by
    have hreal : Continuous (fun x : ℝ => cauchyPDFReal ω₀ Δ x) := by
      simp only [cauchyPDFReal_def]
      refine Continuous.mul (Continuous.mul continuous_const continuous_const)
        (Continuous.inv₀ ?_ ?_)
      · exact ((continuous_id.sub continuous_const).pow 2).add continuous_const
      · intro x
        have hpos : 0 < (x - ω₀) ^ 2 + (Δ : ℝ) ^ 2 := by positivity
        exact ne_of_gt hpos
    exact Complex.continuous_ofReal.comp hreal
  have hpole : (poleLower ω₀ Δ).im ≤ 0 := by
    rw [poleLower_im]
    linarith
  have hp1 : ‖β (poleLower ω₀ Δ)‖ ≤ 1 := hβ1 _ hpole
  have hconst : Integrable
      (fun x : ℝ => β (poleLower ω₀ Δ) * (cauchyPDFReal ω₀ Δ x : ℂ)) := by
    have hbase : Integrable (cauchyPDFReal ω₀ Δ) := integrable_cauchyPDFReal ω₀
    refine hbase.mono' (continuous_const.mul hcontL).aestronglyMeasurable ?_
    filter_upwards with x
    have hpos : 0 ≤ cauchyPDFReal ω₀ Δ x := (cauchyPDF_pos ω₀ hΔne x).le
    calc ‖β (poleLower ω₀ Δ) * (cauchyPDFReal ω₀ Δ x : ℂ)‖
        ≤ ‖β (poleLower ω₀ Δ)‖ * ‖(cauchyPDFReal ω₀ Δ x : ℂ)‖ := norm_mul_le _ _
      _ ≤ 1 * cauchyPDFReal ω₀ Δ x := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
          exact mul_le_mul_of_nonneg_right hp1 hpos
      _ = cauchyPDFReal ω₀ Δ x := one_mul _
  calc ∫ ω : ℝ, β ω * (cauchyPDFReal ω₀ Δ ω : ℂ)
      = ∫ x : ℝ, (β (poleLower ω₀ Δ) * (cauchyPDFReal ω₀ Δ x : ℂ)
        + lorentzDiff ω₀ Δ β x) := by
        refine integral_congr_ae ?_
        filter_upwards with x
        rw [lorentzDiff_eq_on_real ω₀ Δ hΔ β x]
        ring
    _ = (∫ x : ℝ, β (poleLower ω₀ Δ) * (cauchyPDFReal ω₀ Δ x : ℂ))
        + ∫ x : ℝ, lorentzDiff ω₀ Δ β x :=
        integral_add hconst hHI
    _ = β (poleLower ω₀ Δ) := by
        rw [hH0, add_zero, integral_const_mul, integral_complex_ofReal,
          integral_cauchyPDFReal_eq_one _ hΔne, Complex.ofReal_one, mul_one]
    _ = β (ω₀ - (Δ : ℝ) * I) := rfl

end WantedExt.Biology.Neuroscience.OttAntonsenWanted
