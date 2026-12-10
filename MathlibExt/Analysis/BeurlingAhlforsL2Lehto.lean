/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BeurlingAhlfors
import MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# L² isometry and Lehto lower bound for the Beurling--Ahlfors transform

This file proves the `L²` isometry `beurlingNorm 2 = 1` and Lehto's sharp lower bound
`pstar p - 1 ≤ beurlingNorm p` for all `1 < p` (including existence of an admissible `L^p`
bound via Calderón--Zygmund theory, Marcinkiewicz interpolation, duality, and Cotlar's
inequality for almost-everywhere convergence of the principal value).
-/

namespace MathlibExt.Analysis.BeurlingAhlforsL2Lehto

open MeasureTheory Filter Topology Set Complex
open MathlibExt.Analysis.BeurlingAhlfors
open scoped ENNReal NNReal Real FourierTransform SchwartzMap RealInnerProductSpace

/-! ### Section 1: Polar coordinate helpers and truncated Beurling--Ahlfors properties -/

private lemma measurableSet_gt_norm_sub (z : ℂ) (ε : ℝ) :
    MeasurableSet {w : ℂ | ε < ‖w - z‖} :=
  measurableSet_lt measurable_const (by fun_prop)

private lemma measurableSet_lt_norm_sub (z : ℂ) (R : ℝ) :
    MeasurableSet {w : ℂ | ‖w - z‖ < R} :=
  measurableSet_lt (by fun_prop) measurable_const

private lemma measurableSet_ge_norm_sub (z : ℂ) (R : ℝ) :
    MeasurableSet {w : ℂ | R ≤ ‖w - z‖} :=
  measurableSet_le measurable_const (by fun_prop)

private lemma measurableSet_annulus_sub (z : ℂ) (a b : ℝ) :
    MeasurableSet {w : ℂ | a < ‖w - z‖ ∧ ‖w - z‖ < b} :=
  (measurableSet_gt_norm_sub z a).inter (measurableSet_lt_norm_sub z b)

private lemma measurableSet_gt_norm (ε : ℝ) :
    MeasurableSet {w : ℂ | ε < ‖w‖} :=
  measurableSet_lt measurable_const continuous_norm.measurable

private lemma measurableSet_lt_norm (R : ℝ) :
    MeasurableSet {w : ℂ | ‖w‖ < R} :=
  measurableSet_lt continuous_norm.measurable measurable_const

private lemma measurableSet_annulus (a b : ℝ) :
    MeasurableSet {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} :=
  (measurableSet_gt_norm a).inter (measurableSet_lt_norm b)

private theorem polarCoord_symm_eq_mul_exp (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) := by
  rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  push_cast
  ring

private theorem lintegral_radial {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w : ℂ, f ‖w‖ = ENNReal.ofReal (2 * Real.pi) *
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * f r := by
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  have hcongr : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)),
      ENNReal.ofReal p.1 • f ‖Complex.polarCoord.symm p‖ = ENNReal.ofReal p.1 * f p.1 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    simp only [smul_eq_mul, Complex.norm_polarCoord_symm, abs_of_pos hp.1]
  rw [lintegral_congr_ae hcongr, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hf1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f p.1) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hf.comp measurable_fst)
  rw [lintegral_prod _ hf1.aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
  congr 2
  ring

private theorem lintegral_norm_rpow_Ioi {s ε : ℝ} (hs : s < -2) (hε : 0 < ε) :
    ∫⁻ w in {w : ℂ | ε < ‖w‖}, ENNReal.ofReal (‖w‖ ^ s) =
      ENNReal.ofReal (-2 * Real.pi * ε ^ (s + 2) / (s + 2)) := by
  have hmeas : Measurable (fun r : ℝ =>
      Set.indicator (Ioi ε) (fun t => ENNReal.ofReal (t ^ s)) r) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const s)).indicator measurableSet_Ioi
  rw [← lintegral_indicator (measurableSet_gt_norm ε)]
  have h1 : Set.indicator {w : ℂ | ε < ‖w‖} (fun w : ℂ => ENNReal.ofReal (‖w‖ ^ s)) =
      fun w : ℂ => Set.indicator (Ioi ε) (fun r => ENNReal.ofReal (r ^ s)) ‖w‖ := by
    ext w; by_cases hw : ε < ‖w‖ <;> simp [hw]
  rw [h1, lintegral_radial hmeas]
  have h2 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
      Set.indicator (Ioi ε) (fun t => ENNReal.ofReal (t ^ s)) r =
      ∫⁻ r in Ioi ε, ENNReal.ofReal (r ^ (s + 1)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    congr 1; ext r
    by_cases hr : ε < r
    · have hr0 : 0 < r := hε.trans hr
      have hrm : r ∈ Ioi ε := hr
      have hr0m : r ∈ Ioi (0 : ℝ) := hr0
      rw [indicator_of_mem hr0m, indicator_of_mem hrm, indicator_of_mem hrm,
        ← ENNReal.ofReal_mul hr0.le]
      congr 1
      rw [Real.rpow_add hr0, Real.rpow_one, mul_comm]
    · by_cases hr0 : 0 < r <;> simp [hr, hr0]
  rw [h2]
  have hint : IntegrableOn (fun r : ℝ => r ^ (s + 1)) (Ioi ε) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hε
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [integral_Ioi_rpow_of_lt (by linarith) hε, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsp : s + 1 + 1 = s + 2 := by ring
    rw [hsp]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact Real.rpow_nonneg (hε.trans hr).le _

private theorem integrableOn_norm_rpow_Ioi {s ε : ℝ} (hs : s < -2) (hε : 0 < ε) :
    IntegrableOn (fun w : ℂ => ‖w‖ ^ s) {w : ℂ | ε < ‖w‖} := by
  have hm : AEStronglyMeasurable (fun w : ℂ => ‖w‖ ^ s)
      (volume.restrict {w : ℂ | ε < ‖w‖}) :=
    (continuous_norm.measurable.pow_const s).aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : ∫⁻ w in {w : ℂ | ε < ‖w‖}, ‖‖w‖ ^ s‖ₑ =
      ∫⁻ w in {w : ℂ | ε < ‖w‖}, ENNReal.ofReal (‖w‖ ^ s) := by
    refine setLIntegral_congr_fun (measurableSet_gt_norm ε) fun w _ => ?_
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg w) s)]
  rw [hcongr, lintegral_norm_rpow_Ioi hs hε]
  exact ENNReal.ofReal_lt_top

private theorem integral_norm_rpow_Ioi {s ε : ℝ} (hs : s < -2) (hε : 0 < ε) :
    ∫ w in {w : ℂ | ε < ‖w‖}, ‖w‖ ^ s = -2 * Real.pi * ε ^ (s + 2) / (s + 2) := by
  have hint := integrableOn_norm_rpow_Ioi hs hε
  have hnn : 0 ≤ᵐ[volume.restrict {w : ℂ | ε < ‖w‖}] fun w : ℂ => ‖w‖ ^ s :=
    ae_of_all _ fun w => Real.rpow_nonneg (norm_nonneg w) s
  have h1 := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [lintegral_norm_rpow_Ioi hs hε] at h1
  have hrhs : 0 ≤ -2 * Real.pi * ε ^ (s + 2) / (s + 2) := by
    have hden : s + 2 < 0 := by linarith
    have hnum : -2 * Real.pi * ε ^ (s + 2) ≤ 0 := by
      have : 0 ≤ 2 * Real.pi * ε ^ (s + 2) := by positivity
      linarith
    exact div_nonneg_of_nonpos hnum hden.le
  have hlhs : 0 ≤ ∫ w in {w : ℂ | ε < ‖w‖}, ‖w‖ ^ s :=
    setIntegral_nonneg (measurableSet_gt_norm ε) fun w _ => Real.rpow_nonneg (norm_nonneg w) s
  exact (ENNReal.ofReal_eq_ofReal_iff hlhs hrhs).mp h1

private theorem integrableOn_inv_norm_ball (R : ℝ) :
    IntegrableOn (fun w : ℂ => ‖w‖⁻¹) {w : ℂ | ‖w‖ < R} := by
  have hm : AEStronglyMeasurable (fun w : ℂ => ‖w‖⁻¹) (volume.restrict {w : ℂ | ‖w‖ < R}) :=
    continuous_norm.measurable.inv.aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral]
  have hmeas : Measurable (fun r : ℝ => Set.indicator (Iio R) (fun t => ENNReal.ofReal t⁻¹) r) :=
    (ENNReal.measurable_ofReal.comp measurable_inv).indicator measurableSet_Iio
  have hcongr : ∫⁻ w in {w : ℂ | ‖w‖ < R}, ‖‖w‖⁻¹‖ₑ =
      ∫⁻ w : ℂ, Set.indicator (Iio R) (fun t => ENNReal.ofReal t⁻¹) ‖w‖ := by
    rw [← lintegral_indicator (measurableSet_lt_norm R)]
    congr 1; ext w
    by_cases hw : ‖w‖ < R
    · simp [hw, Real.eNorm_eq_ofReal (inv_nonneg.mpr (norm_nonneg w))]
    · simp [hw]
  rw [hcongr, lintegral_radial hmeas]
  have h2 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
      Set.indicator (Iio R) (fun t => ENNReal.ofReal t⁻¹) r =
      ∫⁻ r in Ioo (0 : ℝ) R, 1 := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    congr 1; ext r
    by_cases hr0 : 0 < r <;> by_cases hrR : r < R
    · simp only [mem_Ioi, mem_Iio, mem_Ioo, indicator_of_mem, hr0, hrR, and_self]
      rw [← ENNReal.ofReal_mul hr0.le, mul_inv_cancel₀ hr0.ne', ENNReal.ofReal_one]
    · simp [hr0, hrR]
    · simp [hr0, hrR]
    · simp [hr0, hrR]
  rw [h2]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, one_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private theorem integral_exp_neg_two_I_mul_theta :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((-2 : ℂ) * Complex.I * θ) = 0 := by
  have hne : (-2 : ℂ) * Complex.I ≠ 0 := by simp
  have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ => Complex.exp ((-2 : ℂ) * Complex.I * t) / ((-2 : ℂ) * Complex.I))
        (Complex.exp ((-2 : ℂ) * Complex.I * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => (-2 : ℂ) * Complex.I * (t : ℂ))
        ((-2 : ℂ) * Complex.I) θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((-2 : ℂ) * Complex.I)
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((-2 : ℂ) * Complex.I * (t : ℂ)))
        (Complex.exp ((-2 : ℂ) * Complex.I * θ) * ((-2 : ℂ) * Complex.I)) θ :=
      (Complex.hasDerivAt_exp _).comp θ h1
    simpa [hne] using h2.div_const ((-2 : ℂ) * Complex.I)
  have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp ((-2 : ℂ) * Complex.I * θ))
      volume (-Real.pi) Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hper : Complex.exp ((-2 : ℂ) * Complex.I * Real.pi) =
      Complex.exp ((-2 : ℂ) * Complex.I * (-Real.pi : ℝ)) := by
    rw [show (-2 : ℂ) * Complex.I * (Real.pi : ℂ) = -(2 * Real.pi * Complex.I) by ring,
      show (-2 : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by
        push_cast; ring,
      Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [hper, sub_self]

private theorem integral_inv_sq_annulus {a b : ℝ} (ha : 0 < a) :
    ∫ w in {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b}, (1 : ℂ) / w ^ 2 = 0 := by
  have hs := measurableSet_annulus a b
  rw [← integral_indicator hs, ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have hint : Integrable (fun p : ℝ × ℝ =>
      p.1 • Set.indicator {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} (fun w => (1 : ℂ) / w ^ 2)
        (Complex.polarCoord.symm p))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    have hbd : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ‖p.1 • Set.indicator {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} (fun w => (1 : ℂ) / w ^ 2)
          (Complex.polarCoord.symm p)‖ ≤
          Set.indicator (Ioo a b) (fun _ : ℝ => a⁻¹) p.1 := by
      rintro ⟨r, θ⟩ ⟨hr0, _⟩
      simp only [mem_Ioi] at hr0
      by_cases hmem : a < r ∧ r < b
      · have hsymm : Complex.polarCoord.symm (r, θ) ∈ {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} := by
          simpa [Complex.norm_polarCoord_symm, abs_of_pos hr0] using hmem
        have hmem' : r ∈ Ioo a b := hmem
        rw [indicator_of_mem hsymm, indicator_of_mem hmem', norm_smul, Real.norm_of_nonneg hr0.le,
          norm_div, norm_one, norm_pow, Complex.norm_polarCoord_symm, abs_of_pos hr0]
        rw [one_div, sq, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul]
        exact inv_anti₀ ha hmem.1.le
      · have hnsymm : Complex.polarCoord.symm (r, θ) ∉ {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} := by
          simpa [Complex.norm_polarCoord_symm, abs_of_pos hr0] using hmem
        have hnmem : r ∉ Ioo a b := hmem
        rw [indicator_of_notMem hnsymm, indicator_of_notMem hnmem, smul_zero, norm_zero]
    have hdom : Integrable (fun p : ℝ × ℝ => Set.indicator (Ioo a b) (fun _ : ℝ => a⁻¹) p.1)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
      have h1 : Integrable (Set.indicator (Ioo a b) (fun _ : ℝ => a⁻¹))
          (volume.restrict (Ioi (0 : ℝ))) := by
        refine (integrable_indicator_iff measurableSet_Ioo).mpr ?_
        have hfin : (volume.restrict (Ioi (0 : ℝ))) (Ioo a b) ≠ ∞ := by
          rw [Measure.restrict_apply measurableSet_Ioo]
          exact ne_top_of_le_ne_top (by simp) (measure_mono Set.inter_subset_left)
        exact integrableOn_const hfin
      have h2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioo (-Real.pi) Real.pi)) :=
        integrableOn_const (by simp)
      simpa using h1.mul_prod h2
    refine hdom.mono' ?_ ?_
    · refine continuous_fst.aestronglyMeasurable.smul ?_
      have hm1 : Measurable (Set.indicator {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b}
          (fun w => (1 : ℂ) / w ^ 2)) :=
        (measurable_const.div (measurable_id.pow_const 2)).indicator hs
      exact (hm1.comp (Complex.measurableEquivRealProd.symm.measurable.comp
        continuous_polarCoord_symm.measurable)).aestronglyMeasurable
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
      exact hbd p hp
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hint]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  simp only [mem_Ioi] at hr
  change ∫ θ in Ioo (-Real.pi) Real.pi,
      r • Set.indicator {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} (fun w => (1 : ℂ) / w ^ 2)
        (Complex.polarCoord.symm (r, θ)) = 0
  by_cases hmem : a < r ∧ r < b
  · have hfun : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
        r • Set.indicator {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} (fun w => (1 : ℂ) / w ^ 2)
          (Complex.polarCoord.symm (r, θ)) =
          ((r : ℂ)⁻¹) * Complex.exp ((-2 : ℂ) * Complex.I * θ) := by
      intro θ _
      have hsymm : Complex.polarCoord.symm (r, θ) ∈ {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} := by
        simpa [Complex.norm_polarCoord_symm, abs_of_pos hr] using hmem
      rw [indicator_of_mem hsymm, polarCoord_symm_eq_mul_exp, Complex.real_smul]
      dsimp only
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      rw [mul_pow, ← Complex.exp_nat_mul]
      have hexp : (Complex.exp ((2 : ℕ) * ((θ : ℂ) * Complex.I)))⁻¹ =
          Complex.exp ((-2 : ℂ) * Complex.I * θ) := by
        rw [← Complex.exp_neg]; congr 1; push_cast; ring
      rw [one_div, mul_inv, hexp]
      field_simp [hr0]
    rw [setIntegral_congr_fun measurableSet_Ioo hfun, integral_const_mul]
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    rw [integral_exp_neg_two_I_mul_theta, mul_zero]
  · refine setIntegral_eq_zero_of_forall_eq_zero fun θ _ => ?_
    have hnsymm : Complex.polarCoord.symm (r, θ) ∉ {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} := by
      simpa [Complex.norm_polarCoord_symm, abs_of_pos hr] using hmem
    rw [indicator_of_notMem hnsymm, smul_zero]

private noncomputable def beurlingKernel (ε : ℝ) (w : ℂ) : ℂ :=
  if ε < ‖w‖ then -(1 / (Real.pi : ℂ)) / w ^ 2 else 0

private noncomputable def beurlingKernelAnn (ε R : ℝ) (w : ℂ) : ℂ :=
  if ε < ‖w‖ ∧ ‖w‖ < R then -(1 / (Real.pi : ℂ)) / w ^ 2 else 0

private theorem beurlingTrunc_eq_integral_sub (ε : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    beurlingTrunc ε f z = ∫ u, beurlingKernel ε u * f (z - u) := by
  rw [beurlingTrunc]
  have hs := measurableSet_gt_norm_sub z ε
  rw [← integral_indicator hs, ← integral_const_mul]
  have hcomp : ∫ w : ℂ, -(1 / (Real.pi : ℂ)) *
      Set.indicator {w : ℂ | ε < ‖w - z‖} (fun w => f w / (z - w) ^ 2) w =
      ∫ u : ℂ, -(1 / (Real.pi : ℂ)) *
      Set.indicator {w : ℂ | ε < ‖w - z‖} (fun w => f w / (z - w) ^ 2) (z - u) :=
    (integral_sub_left_eq_self _ volume z).symm
  rw [hcomp]
  congr 1; ext u
  have hnorm : ‖(z - u) - z‖ = ‖u‖ := by simp
  by_cases hu : ε < ‖u‖
  · have hmem : z - u ∈ {w : ℂ | ε < ‖w - z‖} := by simpa [hnorm] using hu
    simp only [indicator_of_mem hmem, beurlingKernel, hu, ↓reduceIte, sub_sub_cancel]
    ring
  · have hnmem : z - u ∉ {w : ℂ | ε < ‖w - z‖} := by simpa [hnorm] using hu
    simp [hnmem, beurlingKernel, hu]

private theorem integrableOn_beurlingTrunc_of_memLp {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    IntegrableOn (fun w => f w / (z - w) ^ 2) {w : ℂ | ε < ‖w - z‖} := by
  have hs := measurableSet_gt_norm_sub z ε
  have hm : AEStronglyMeasurable (fun w => f w / (z - w) ^ 2)
      (volume.restrict {w : ℂ | ε < ‖w - z‖}) := by
    have hinv : Measurable (fun w : ℂ => ((z - w) ^ 2)⁻¹) := by fun_prop
    have : (fun w => f w / (z - w) ^ 2) = fun w => f w * ((z - w) ^ 2)⁻¹ := by
      ext w; rw [div_eq_mul_inv]
    rw [this]
    exact (hf.aestronglyMeasurable.mul hinv.aestronglyMeasurable).mono_measure
      Measure.restrict_le_self
  rcases eq_or_lt_of_le hp with rfl | hp1
  · have hf1 : Integrable f := memLp_one_iff_integrable.mp (by simpa using hf)
    refine (hf1.norm.const_mul (ε ^ 2)⁻¹).integrableOn.mono' hm ?_
    filter_upwards [ae_restrict_mem hs] with w hw
    have hw' : ε < ‖w - z‖ := hw
    rw [norm_div, norm_pow, norm_sub_rev, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (sq_pos_of_pos hε) (pow_le_pow_left₀ hε.le hw'.le 2)) (norm_nonneg _)
  · let q : ℝ := p / (p - 1)
    have hq1 : 1 < q := by
      dsimp [q]; rw [one_lt_div (by linarith)]; linarith
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp1, ?_⟩
      dsimp [q]
      field_simp [show p - 1 ≠ 0 by linarith]
      ring
    have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 := by
      refine ⟨?_⟩
      rw [← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_inv_of_pos (by linarith),
        ← ENNReal.ofReal_add (by positivity) (by positivity), hpq.inv_add_inv_eq_inv]
      simp
    have hg : MemLp (Set.indicator {w : ℂ | ε < ‖w - z‖} (fun w : ℂ => ((z - w) ^ 2)⁻¹))
        (ENNReal.ofReal q) volume := by
      have hm' : AEStronglyMeasurable
          (Set.indicator {w : ℂ | ε < ‖w - z‖} (fun w : ℂ => ((z - w) ^ 2)⁻¹)) volume := by
        have hinv : Measurable (fun w : ℂ => ((z - w) ^ 2)⁻¹) := by fun_prop
        exact (hinv.indicator hs).aestronglyMeasurable
      have hlt : eLpNorm (Set.indicator {w : ℂ | ε < ‖w - z‖} (fun w : ℂ => ((z - w) ^ 2)⁻¹))
          (ENNReal.ofReal q) volume < ∞ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofReal_ne_top hm']
        rw [ENNReal.toReal_ofReal (by positivity)]
        refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
        have htrans : ∫⁻ w : ℂ, ‖Set.indicator {w : ℂ | ε < ‖w - z‖}
            (fun w : ℂ => ((z - w) ^ 2)⁻¹) w‖ₑ ^ q =
            ∫⁻ u in {u : ℂ | ε < ‖u‖}, ENNReal.ofReal (‖u‖ ^ (-2 * q)) := by
          rw [← (Measure.measurePreserving_sub_left volume z).lintegral_comp_emb
            (measurableEmbedding_subLeft z)]
          rw [← lintegral_indicator (measurableSet_gt_norm ε)]
          congr 1; ext u
          by_cases hu : ε < ‖u‖
          · have hmem : z - u ∈ {w : ℂ | ε < ‖w - z‖} := by simpa using hu
            have hum : u ∈ {u : ℂ | ε < ‖u‖} := hu
            rw [indicator_of_mem hmem, indicator_of_mem hum, sub_sub_cancel]
            have hu0 : 0 < ‖u‖ := hε.trans hu
            rw [eNorm_inv (pow_ne_zero 2 (norm_pos_iff.mp hu0)), eNorm_pow,
              eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
              ← ENNReal.ofReal_pow (norm_nonneg u),
              ← ENNReal.ofReal_inv_of_pos (pow_pos hu0 2),
              ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (pow_pos hu0 2))]
            congr 1
            rw [Real.inv_rpow (pow_nonneg (norm_nonneg u) 2), ← Real.rpow_natCast,
              ← Real.rpow_mul (norm_nonneg u), ← Real.rpow_neg (norm_nonneg u)]
            congr 1; push_cast; ring
          · have hnmem : z - u ∉ {w : ℂ | ε < ‖w - z‖} := by simpa using hu
            have hnum : u ∉ {u : ℂ | ε < ‖u‖} := hu
            rw [indicator_of_notMem hnmem, indicator_of_notMem hnum, eNorm_zero]
            exact ENNReal.zero_rpow_of_pos (by positivity)
        rw [htrans, lintegral_norm_rpow_Ioi (by linarith) hε]
        exact ENNReal.ofReal_lt_top.ne
      exact hlt
    have hmul : Integrable (fun w => f w *
        Set.indicator {w : ℂ | ε < ‖w - z‖} (fun w : ℂ => ((z - w) ^ 2)⁻¹) w) :=
      hf.integrable_mul hg
    exact (integrable_indicator_iff hs).mp <| hmul.congr (ae_of_all _ fun w => by
      by_cases hw : ε < ‖w - z‖ <;> simp [hw, div_eq_mul_inv])

private theorem continuousOn_beurlingTrunc_of_memLp {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) (z : ℂ) :
    ContinuousOn (fun ε => beurlingTrunc ε f z) (Set.Ioi 0) := by
  intro ε₀ hε₀
  simp only [mem_Ioi] at hε₀
  rw [ContinuousWithinAt]
  have heq : ∀ ε, beurlingTrunc ε f z =
      -(1 / (Real.pi : ℂ)) * ∫ w, Set.indicator {w : ℂ | ε < ‖w - z‖}
        (fun w => f w / (z - w) ^ 2) w := fun ε => by
    rw [beurlingTrunc, integral_indicator (measurableSet_gt_norm_sub z ε)]
  simp_rw [heq]
  refine Tendsto.const_mul _ ?_
  have hdom := integrableOn_beurlingTrunc_of_memLp hp hf (half_pos hε₀) z
  have hbound : Integrable (Set.indicator {w : ℂ | ε₀ / 2 < ‖w - z‖}
      (fun w => ‖f w / (z - w) ^ 2‖)) :=
    (integrable_indicator_iff (measurableSet_gt_norm_sub z (ε₀ / 2))).mpr hdom.norm
  refine tendsto_integral_filter_of_dominated_convergence
      (Set.indicator {w : ℂ | ε₀ / 2 < ‖w - z‖} (fun w => ‖f w / (z - w) ^ 2‖)) ?_ ?_ hbound ?_
  · refine Eventually.of_forall fun ε => ?_
    have hinv : Measurable (fun w : ℂ => ((z - w) ^ 2)⁻¹) := by fun_prop
    have hdiv : AEStronglyMeasurable (fun w => f w / (z - w) ^ 2) volume := by
      have : (fun w => f w / (z - w) ^ 2) = fun w => f w * ((z - w) ^ 2)⁻¹ := by
        ext w; rw [div_eq_mul_inv]
      rw [this]
      exact hf.aestronglyMeasurable.mul hinv.aestronglyMeasurable
    exact hdiv.indicator (measurableSet_gt_norm_sub z ε)
  · have hnhds : Ioi (ε₀ / 2) ∈ 𝓝[Ioi 0] ε₀ :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (half_lt_self hε₀))
    filter_upwards [hnhds] with ε hε
    refine ae_of_all _ fun w => ?_
    by_cases hw : ε < ‖w - z‖
    · have hw2 : ε₀ / 2 < ‖w - z‖ := lt_trans hε hw
      have hwm : w ∈ {w : ℂ | ε < ‖w - z‖} := hw
      have hw2m : w ∈ {w : ℂ | ε₀ / 2 < ‖w - z‖} := hw2
      rw [indicator_of_mem hwm, indicator_of_mem hw2m]
    · have hwnm : w ∉ {w : ℂ | ε < ‖w - z‖} := hw
      rw [indicator_of_notMem hwnm, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
  · have hsphere : volume (Metric.sphere z ε₀) = 0 := Measure.addHaar_sphere volume z ε₀
    have hae : ∀ᵐ w ∂volume, ‖w - z‖ ≠ ε₀ := by
      rw [ae_iff]
      convert hsphere using 2
      ext w; simp
    filter_upwards [hae] with w hw
    rcases lt_or_gt_of_ne hw with hlt | hgt
    · have hnm0 : w ∉ {w : ℂ | ε₀ < ‖w - z‖} := not_lt.mpr hlt.le
      have hev : (fun ε => Set.indicator {w : ℂ | ε < ‖w - z‖}
          (fun w => f w / (z - w) ^ 2) w) =ᶠ[𝓝[Ioi 0] ε₀] fun _ => 0 := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hlt)] with ε hε
        have hnm : w ∉ {w : ℂ | ε < ‖w - z‖} := not_lt.mpr (le_of_lt hε)
        exact indicator_of_notMem hnm _
      rw [indicator_of_notMem hnm0]
      exact tendsto_const_nhds.congr' hev.symm
    · have hm0 : w ∈ {w : ℂ | ε₀ < ‖w - z‖} := hgt
      have hev : (fun ε => Set.indicator {w : ℂ | ε < ‖w - z‖}
          (fun w => f w / (z - w) ^ 2) w) =ᶠ[𝓝[Ioi 0] ε₀] fun _ => f w / (z - w) ^ 2 := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hgt)] with ε hε
        have hm : w ∈ {w : ℂ | ε < ‖w - z‖} := hε
        exact indicator_of_mem hm _
      rw [indicator_of_mem hm0]
      exact tendsto_const_nhds.congr' hev.symm

private theorem beurlingTrunc_congr_ae {ε : ℝ} {f g : ℂ → ℂ} (h : f =ᵐ[volume] g) (z : ℂ) :
    beurlingTrunc ε f z = beurlingTrunc ε g z := by
  simp only [beurlingTrunc]
  congr 1
  refine setIntegral_congr_ae (measurableSet_gt_norm_sub z ε) ?_
  filter_upwards [h] with w hw _
  rw [hw]

private theorem beurlingTransform_congr_ae {f g : ℂ → ℂ} (h : f =ᵐ[volume] g) :
    beurlingTransform f = beurlingTransform g := by
  ext z
  simp only [beurlingTransform]
  congr 1
  ext ε
  exact beurlingTrunc_congr_ae h z

private theorem beurlingTransform_zero : beurlingTransform 0 = 0 := by
  ext z
  simp only [beurlingTransform, beurlingTrunc, Pi.zero_apply, zero_div, integral_zero, mul_zero]
  exact tendsto_const_nhds.limUnder_eq

private theorem tendsto_beurlingTrunc_of_schwartz (φ : 𝓢(ℂ, ℂ)) (z : ℂ) :
    ∃ L : ℂ, Tendsto (fun ε => beurlingTrunc ε φ z) (𝓝[Set.Ioi 0] 0) (𝓝 L) := by
  obtain ⟨C, _, hC⟩ := φ.decay 0 1
  have hlip : ∀ w : ℂ, ‖φ w - φ z‖ ≤ C * ‖w - z‖ := by
    intro w
    have hdiff : Differentiable ℝ (φ : ℂ → ℂ) := φ.differentiable
    have hbd : ∀ x : ℂ, ‖fderiv ℝ (φ : ℂ → ℂ) x‖ ≤ C := by
      intro x
      have hx := hC x
      simpa [norm_iteratedFDeriv_one] using hx
    simpa [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hdiff x) (fun x _ => hbd x) convex_univ (mem_univ z) (mem_univ w)
  have hint_in : IntegrableOn (fun w : ℂ => (φ w - φ z) / (z - w) ^ 2) {w : ℂ | ‖w - z‖ < 1} := by
    have hs := measurableSet_lt_norm_sub z 1
    have hdom : IntegrableOn (fun w : ℂ => C * ‖w - z‖⁻¹) {w : ℂ | ‖w - z‖ < 1} := by
      have h1 : IntegrableOn (fun u : ℂ => ‖u‖⁻¹) {u : ℂ | ‖u‖ < 1} :=
        integrableOn_inv_norm_ball 1
      have h2 : IntegrableOn (fun w : ℂ => ‖w - z‖⁻¹) {w : ℂ | ‖w - z‖ < 1} := by
        have htrans := (Measure.measurePreserving_sub_left volume z).integrable_comp_emb
          (measurableEmbedding_subLeft z) (g := Set.indicator {u : ℂ | ‖u‖ < 1} (fun u => ‖u‖⁻¹))
        have h1' : Integrable (Set.indicator {u : ℂ | ‖u‖ < 1} (fun u : ℂ => ‖u‖⁻¹)) volume :=
          (integrable_indicator_iff (measurableSet_lt_norm 1)).mpr h1
        exact (integrable_indicator_iff hs).mp <| (htrans.mpr h1').congr
          (ae_of_all _ fun w => by
            by_cases hw : ‖w - z‖ < 1
            · have hw' : z - w ∈ {u : ℂ | ‖u‖ < 1} := by simpa [norm_sub_rev] using hw
              have hwm : w ∈ {w : ℂ | ‖w - z‖ < 1} := hw
              simp only [Function.comp_apply, indicator_of_mem hw', indicator_of_mem hwm]
              rw [norm_sub_rev]
            · have hw' : z - w ∉ {u : ℂ | ‖u‖ < 1} := by simpa [norm_sub_rev] using hw
              have hwm : w ∉ {w : ℂ | ‖w - z‖ < 1} := hw
              simp only [Function.comp_apply, indicator_of_notMem hw', indicator_of_notMem hwm])
      exact h2.const_mul C
    refine hdom.mono' ?_ ?_
    · have hinv : Measurable (fun w : ℂ => ((z - w) ^ 2)⁻¹) := by fun_prop
      have : (fun w : ℂ => (φ w - φ z) / (z - w) ^ 2) =
          fun w => (φ w - φ z) * ((z - w) ^ 2)⁻¹ := by ext w; rw [div_eq_mul_inv]
      rw [this]
      exact ((φ.continuous.sub continuous_const).aestronglyMeasurable.mul
        hinv.aestronglyMeasurable).mono_measure Measure.restrict_le_self
    · filter_upwards [ae_restrict_mem hs] with w _
      by_cases hwz : w = z
      · subst hwz; simp
      · have hpos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
        rw [norm_div, norm_pow, norm_sub_rev z w]
        calc ‖φ w - φ z‖ / ‖w - z‖ ^ 2
            ≤ (C * ‖w - z‖) / ‖w - z‖ ^ 2 :=
              div_le_div_of_nonneg_right (hlip w) (sq_nonneg _)
          _ = C * ‖w - z‖⁻¹ := by field_simp [hpos.ne']
  have hint_out : IntegrableOn (fun w : ℂ => φ w / (z - w) ^ 2) {w : ℂ | (1 : ℝ) ≤ ‖w - z‖} := by
    have h1 := integrableOn_beurlingTrunc_of_memLp (p := 2) (by norm_num)
      (by simpa using φ.memLp 2 volume) (by norm_num : (0 : ℝ) < 1 / 2) z
    refine h1.mono_set fun w hw => ?_
    have hw' : (1 : ℝ) ≤ ‖w - z‖ := hw
    change (1 / 2 : ℝ) < ‖w - z‖; linarith
  refine ⟨-(1 / (Real.pi : ℂ)) *
    ((∫ w in {w : ℂ | ‖w - z‖ < 1}, (φ w - φ z) / (z - w) ^ 2) +
     ∫ w in {w : ℂ | (1 : ℝ) ≤ ‖w - z‖}, φ w / (z - w) ^ 2), ?_⟩
  have hev : (fun ε => beurlingTrunc ε φ z) =ᶠ[𝓝[Set.Ioi 0] (0 : ℝ)]
      fun ε => -(1 / (Real.pi : ℂ)) *
        ((∫ w in {w : ℂ | ε < ‖w - z‖ ∧ ‖w - z‖ < 1}, (φ w - φ z) / (z - w) ^ 2) +
         ∫ w in {w : ℂ | (1 : ℝ) ≤ ‖w - z‖}, φ w / (z - w) ^ 2) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[Set.Ioi 0] 0 :=
      inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds zero_lt_one)
    filter_upwards [hmem] with ε ⟨hε0, hε1⟩
    rw [beurlingTrunc]
    congr 1
    have hsplit : {w : ℂ | ε < ‖w - z‖} =
        {w : ℂ | ε < ‖w - z‖ ∧ ‖w - z‖ < 1} ∪ {w : ℂ | (1 : ℝ) ≤ ‖w - z‖} := by
      ext w; simp only [mem_ofPred_eq, mem_union]; constructor
      · intro h; by_cases h1 : ‖w - z‖ < 1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr (not_lt.mp h1)
      · rintro (⟨h, _⟩ | h)
        · exact h
        · exact hε1.trans_le h
    have hdisj : Disjoint {w : ℂ | ε < ‖w - z‖ ∧ ‖w - z‖ < 1} {w : ℂ | (1 : ℝ) ≤ ‖w - z‖} :=
      Set.disjoint_left.mpr fun w hw1 hw2 => not_lt.mpr hw2 hw1.2
    have hm1 := measurableSet_annulus_sub z ε 1
    have hm2 := measurableSet_ge_norm_sub z 1
    have hint_all := integrableOn_beurlingTrunc_of_memLp (p := 2) (by norm_num)
      (by simpa using φ.memLp 2 volume) hε0 z
    have hint1 : IntegrableOn (fun w : ℂ => φ w / (z - w) ^ 2)
        {w : ℂ | ε < ‖w - z‖ ∧ ‖w - z‖ < 1} :=
      hint_all.mono_set fun w hw => hw.1
    rw [hsplit, setIntegral_union hdisj hm2 hint1 hint_out]
    congr 1
    have hconst_int : IntegrableOn (fun w : ℂ => φ z / (z - w) ^ 2)
        {w : ℂ | ε < ‖w - z‖ ∧ ‖w - z‖ < 1} := by
      have hvol : volume {w : ℂ | ε < ‖w - z‖ ∧ ‖w - z‖ < 1} ≠ ⊤ := by
        refine ne_top_of_le_ne_top ?_ (measure_mono (t := Metric.ball z 1) fun w hw => ?_)
        · rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (by simp) (by simp)
        · simpa [Metric.mem_ball, dist_eq_norm] using hw.2
      refine (integrableOn_const hvol (C := ‖φ z‖ / ε ^ 2)).mono' ?_ ?_
      · have hinv : Measurable (fun w : ℂ => ((z - w) ^ 2)⁻¹) := by fun_prop
        have : (fun w : ℂ => φ z / (z - w) ^ 2) = fun w => φ z * ((z - w) ^ 2)⁻¹ := by
          ext w; rw [div_eq_mul_inv]
        rw [this]
        exact (measurable_const.mul hinv).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hm1] with w hw
        rw [norm_div, norm_pow, norm_sub_rev]
        exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hε0)
          (pow_le_pow_left₀ hε0.le hw.1.le 2)
    have hconst_zero : ∫ w in {w : ℂ | ε < ‖w - z‖ ∧ ‖w - z‖ < 1}, φ z / (z - w) ^ 2 = 0 := by
      have hrew : (fun w : ℂ => φ z / (z - w) ^ 2) = fun w => φ z * ((1 : ℂ) / (z - w) ^ 2) := by
        ext w; ring
      rw [hrew, integral_const_mul]
      have htrans : ∫ w in {w : ℂ | ε < ‖w - z‖ ∧ ‖w - z‖ < 1}, (1 : ℂ) / (z - w) ^ 2 =
          ∫ u in {u : ℂ | ε < ‖u‖ ∧ ‖u‖ < 1}, (1 : ℂ) / u ^ 2 := by
        rw [← integral_indicator hm1, ← integral_indicator (measurableSet_annulus ε 1)]
        rw [← integral_sub_left_eq_self _ volume z]
        congr 1; ext u
        by_cases hu : ε < ‖u‖ ∧ ‖u‖ < 1 <;> simp [hu]
      rw [htrans, integral_inv_sq_annulus hε0, mul_zero]
    have hsub : ∫ w in {w : ℂ | ε < ‖w - z‖ ∧ ‖w - z‖ < 1}, (φ w - φ z) / (z - w) ^ 2 =
        (∫ w in {w : ℂ | ε < ‖w - z‖ ∧ ‖w - z‖ < 1}, φ w / (z - w) ^ 2) -
        ∫ w in {w : ℂ | ε < ‖w - z‖ ∧ ‖w - z‖ < 1}, φ z / (z - w) ^ 2 := by
      simp_rw [sub_div]
      exact integral_sub hint1 hconst_int
    rw [hsub, hconst_zero, sub_zero]
  refine Tendsto.congr' hev.symm ?_
  refine Tendsto.const_mul _ (Tendsto.add ?_ tendsto_const_nhds)
  have h1 : (fun ε : ℝ => ∫ w in {w : ℂ | ε < ‖w - z‖ ∧ ‖w - z‖ < 1},
      (φ w - φ z) / (z - w) ^ 2) =
      fun ε => ∫ w, Set.indicator {w : ℂ | ε < ‖w - z‖ ∧ ‖w - z‖ < 1}
        (fun w => (φ w - φ z) / (z - w) ^ 2) w := by
    ext ε
    exact (integral_indicator (measurableSet_annulus_sub z ε 1)).symm
  rw [h1, ← integral_indicator (measurableSet_lt_norm_sub z 1)]
  refine tendsto_integral_filter_of_dominated_convergence
      (Set.indicator {w : ℂ | ‖w - z‖ < 1} (fun w => ‖(φ w - φ z) / (z - w) ^ 2‖)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun ε => ?_
    have hinv : Measurable (fun w : ℂ => ((z - w) ^ 2)⁻¹) := by fun_prop
    have hdiv : AEStronglyMeasurable (fun w : ℂ => (φ w - φ z) / (z - w) ^ 2) volume := by
      have : (fun w : ℂ => (φ w - φ z) / (z - w) ^ 2) =
          fun w => (φ w - φ z) * ((z - w) ^ 2)⁻¹ := by ext w; rw [div_eq_mul_inv]
      rw [this]
      exact (φ.continuous.sub continuous_const).aestronglyMeasurable.mul hinv.aestronglyMeasurable
    exact hdiv.indicator (measurableSet_annulus_sub z ε 1)
  · refine Eventually.of_forall fun ε => ae_of_all _ fun w => ?_
    by_cases hw : ε < ‖w - z‖ ∧ ‖w - z‖ < 1
    · have hwm : w ∈ {w : ℂ | ε < ‖w - z‖ ∧ ‖w - z‖ < 1} := hw
      have hw1 : w ∈ {w : ℂ | ‖w - z‖ < 1} := hw.2
      rw [indicator_of_mem hwm, indicator_of_mem hw1]
    · have hwnm : w ∉ {w : ℂ | ε < ‖w - z‖ ∧ ‖w - z‖ < 1} := hw
      rw [indicator_of_notMem hwnm, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
  · exact (integrable_indicator_iff (measurableSet_lt_norm_sub z 1)).mpr hint_in.norm
  · have hne : ∀ᵐ w ∂volume, w ≠ z := by
      rw [ae_iff]; simp
    filter_upwards [hne] with w hw
    by_cases h1w : ‖w - z‖ < 1
    · have hpos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
      have hm1 : w ∈ {w : ℂ | ‖w - z‖ < 1} := h1w
      have hev' : (fun ε => Set.indicator {w : ℂ | ε < ‖w - z‖ ∧ ‖w - z‖ < 1}
            (fun w => (φ w - φ z) / (z - w) ^ 2) w) =ᶠ[𝓝[Set.Ioi 0] (0 : ℝ)]
          fun _ => (φ w - φ z) / (z - w) ^ 2 := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hpos)] with ε hε
        have hm : w ∈ {w : ℂ | ε < ‖w - z‖ ∧ ‖w - z‖ < 1} := ⟨hε, h1w⟩
        exact indicator_of_mem hm _
      rw [indicator_of_mem hm1]
      exact tendsto_const_nhds.congr' hev'.symm
    · have hnm1 : w ∉ {w : ℂ | ‖w - z‖ < 1} := h1w
      have hev' : (fun ε => Set.indicator {w : ℂ | ε < ‖w - z‖ ∧ ‖w - z‖ < 1}
            (fun w => (φ w - φ z) / (z - w) ^ 2) w) =ᶠ[𝓝[Set.Ioi 0] (0 : ℝ)]
          fun _ => 0 := by
        filter_upwards with ε
        have hnm : w ∉ {w : ℂ | ε < ‖w - z‖ ∧ ‖w - z‖ < 1} := fun h => h1w h.2
        exact indicator_of_notMem hnm _
      rw [indicator_of_notMem hnm1]
      exact tendsto_const_nhds.congr' hev'.symm

/-! ### Section 2: Fourier multiplier of the truncated kernel and L² isometry -/

private noncomputable def beurlingMult (ξ : ℂ) : ℂ :=
  if ξ = 0 then 0 else starRingEnd ℂ ξ / ξ

private theorem measurable_beurlingMult : Measurable beurlingMult := by
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact Complex.continuous_conj.measurable.div measurable_id

private theorem norm_beurlingMult_of_ne_zero {ξ : ℂ} (hξ : ξ ≠ 0) :
    ‖beurlingMult ξ‖ = 1 := by
  simp [beurlingMult, hξ]

private theorem norm_beurlingMult_le_one (ξ : ℂ) : ‖beurlingMult ξ‖ ≤ 1 := by
  by_cases hξ : ξ = 0
  · simp [beurlingMult, hξ]
  · exact (norm_beurlingMult_of_ne_zero hξ).le

private theorem norm_beurlingMult_ae : ∀ᵐ ξ : ℂ ∂volume, ‖beurlingMult ξ‖ = 1 := by
  have hne : ∀ᵐ ξ : ℂ ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne] with ξ hξ
  exact norm_beurlingMult_of_ne_zero hξ

private theorem mulBeurlingMultL2_memLp (f : Lp (α := ℂ) ℂ 2 volume) :
    MemLp (fun ξ => beurlingMult ξ * (f : ℂ → ℂ) ξ) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun ξ => beurlingMult ξ * (f : ℂ → ℂ) ξ) volume :=
    measurable_beurlingMult.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  refine (Lp.memLp f).mono hmeas ?_
  filter_upwards with ξ
  rw [norm_mul]
  calc ‖beurlingMult ξ‖ * ‖(f : ℂ → ℂ) ξ‖ ≤ 1 * ‖(f : ℂ → ℂ) ξ‖ :=
        mul_le_mul_of_nonneg_right (norm_beurlingMult_le_one ξ) (norm_nonneg _)
    _ = ‖(f : ℂ → ℂ) ξ‖ := one_mul _

private noncomputable def mulBeurlingMultL2Fun (f : Lp (α := ℂ) ℂ 2 volume) :
    Lp (α := ℂ) ℂ 2 volume :=
  (mulBeurlingMultL2_memLp f).toLp _

private theorem mulBeurlingMultL2Fun_coeFn (f : Lp (α := ℂ) ℂ 2 volume) :
    (mulBeurlingMultL2Fun f : ℂ → ℂ) =ᵐ[volume] fun ξ => beurlingMult ξ * (f : ℂ → ℂ) ξ :=
  (mulBeurlingMultL2_memLp f).coeFn_toLp

private noncomputable def mulBeurlingMultL2 :
    Lp (α := ℂ) ℂ 2 volume →ₗᵢ[ℂ] Lp (α := ℂ) ℂ 2 volume where
  toFun := mulBeurlingMultL2Fun
  map_add' f g := by
    apply Lp.ext
    filter_upwards [mulBeurlingMultL2Fun_coeFn (f + g), mulBeurlingMultL2Fun_coeFn f,
      mulBeurlingMultL2Fun_coeFn g, Lp.coeFn_add f g,
      Lp.coeFn_add (mulBeurlingMultL2Fun f) (mulBeurlingMultL2Fun g)] with ξ h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h4 h5 ⊢
    rw [h1, h4, h5, h2, h3, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [mulBeurlingMultL2Fun_coeFn (c • f), mulBeurlingMultL2Fun_coeFn f,
      Lp.coeFn_smul c f, Lp.coeFn_smul c (mulBeurlingMultL2Fun f)] with ξ h1 h2 h3 h4
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h3 h4 ⊢
    rw [h1, h3, h4, h2]
    ring
  norm_map' f := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [mulBeurlingMultL2Fun_coeFn f, norm_beurlingMult_ae] with ξ hξ h1
    change ‖(mulBeurlingMultL2Fun f : ℂ → ℂ) ξ‖ = ‖(f : ℂ → ℂ) ξ‖
    rw [hξ, norm_mul, h1, one_mul]

private noncomputable def beurlingL2 :
    Lp (α := ℂ) ℂ 2 volume →ₗᵢ[ℂ] Lp (α := ℂ) ℂ 2 volume :=
  (Lp.fourierTransformₗᵢ ℂ ℂ).symm.toLinearIsometry.comp
    (mulBeurlingMultL2.comp (Lp.fourierTransformₗᵢ ℂ ℂ).toLinearIsometry)

private theorem fourier_beurlingL2_coeFn (f : Lp (α := ℂ) ℂ 2 volume) :
    ((𝓕 (beurlingL2 f) : Lp (α := ℂ) ℂ 2 volume) : ℂ → ℂ) =ᵐ[volume]
      fun ξ => beurlingMult ξ * ((𝓕 f : Lp (α := ℂ) ℂ 2 volume) : ℂ → ℂ) ξ := by
  have h1 : 𝓕 (beurlingL2 f) = mulBeurlingMultL2 (𝓕 f) := by
    change Lp.fourierTransformₗᵢ ℂ ℂ
      ((Lp.fourierTransformₗᵢ ℂ ℂ).symm (mulBeurlingMultL2 (𝓕 f))) = _
    exact (Lp.fourierTransformₗᵢ ℂ ℂ).apply_symm_apply _
  rw [h1]
  exact mulBeurlingMultL2Fun_coeFn (𝓕 f)

private theorem fourier_toLp_two_ae_eq_fourier {f : ℂ → ℂ} (hf1 : Integrable f)
    (hf2 : MemLp f 2 volume) :
    ((𝓕 (hf2.toLp f) : Lp (α := ℂ) ℂ 2 volume) : ℂ → ℂ) =ᵐ[volume] 𝓕 f := by
  let Flp : Lp (α := ℂ) ℂ 2 volume := 𝓕 (hf2.toLp f)
  let F : ℂ → ℂ := (Flp : ℂ → ℂ)
  have hcontFf : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf1
  have hlocF : LocallyIntegrable F volume := (Lp.memLp Flp).locallyIntegrable (by norm_num)
  have hlocFf : LocallyIntegrable (𝓕 f) volume := hcontFf.locallyIntegrable
  suffices h0 : (fun ξ => F ξ - 𝓕 f ξ) =ᵐ[volume] 0 by
    filter_upwards [h0] with ξ hξ
    exact sub_eq_zero.mp hξ
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hlocF.sub hlocFf) fun g hg_smth hg_cpt => ?_
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
  have hg₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Complex.ofRealCLM ∘ g) :=
    Complex.ofRealCLM.contDiff.comp hg_smth
  let ψ : 𝓢(ℂ, ℂ) := hg₁.toSchwartzMap hg₂
  have hψ_apply : ∀ ξ : ℂ, ψ ξ = (g ξ : ℂ) := fun _ => rfl
  have h1 : ∫ ξ, g ξ • F ξ = (Lp.toTemperedDistributionCLM ℂ volume 2 Flp) ψ := by
    simp only [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only [F]
    rw [hψ_apply, Complex.real_smul, smul_eq_mul]
  have h2 : (Lp.toTemperedDistributionCLM ℂ volume 2 Flp) ψ =
      ∫ x, (𝓕 (ψ : ℂ → ℂ) x) * f x := by
    rw [Lp.toTemperedDistributionCLM_apply]
    change (Lp.toTemperedDistribution (𝓕 (hf2.toLp f))) ψ = _
    rw [← Lp.fourier_toTemperedDistribution_eq,
      TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with x hx
    rw [hx, smul_eq_mul]
    rfl
  have h3 : ∫ x, (𝓕 (ψ : ℂ → ℂ) x) * f x = ∫ ξ, g ξ • (𝓕 f ξ) := by
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (e := Real.fourierChar) (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℂ))
      (L := (innerₗ ℂ)) (f := (ψ : ℂ → ℂ)) (g := f)
      Real.continuous_fourierChar continuous_inner ψ.integrable hf1
    have hLflip : (innerₗ ℂ).flip = innerₗ ℂ := by
      ext x y; exact real_inner_comm x y
    rw [hLflip] at hflip
    calc ∫ x, (𝓕 (ψ : ℂ → ℂ) x) * f x
        = ∫ ξ, (ψ ξ) • (𝓕 f ξ) := hflip
      _ = ∫ ξ, g ξ • (𝓕 f ξ) := by
          refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
          dsimp only
          rw [hψ_apply, Complex.real_smul, smul_eq_mul]
  have hintF : Integrable (fun ξ => g ξ • F ξ) := by
    have h4 : Integrable (fun ξ => ψ ξ * F ξ) := by
      have hψ2 : MemLp (ψ : ℂ → ℂ) 2 volume := ψ.memLp 2 volume
      exact hψ2.integrable_mul (Lp.memLp Flp)
    exact h4.congr (ae_of_all _ fun ξ => by dsimp only; rw [hψ_apply, Complex.real_smul])
  have hintFf : Integrable (fun ξ => g ξ • (𝓕 f ξ)) := by
    have h4 : Integrable (fun ξ => ψ ξ * 𝓕 f ξ) := by
      refine (ψ.integrable.norm.const_mul (∫ x, ‖f x‖)).mono' ?_ ?_
      · exact (ψ.continuous.mul hcontFf).aestronglyMeasurable
      · filter_upwards with ξ
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.norm_fourier_le_integral_norm f ξ) (norm_nonneg _)
    exact h4.congr (ae_of_all _ fun ξ => by dsimp only; rw [hψ_apply, Complex.real_smul])
  have hsub : (fun ξ => g ξ • (F ξ - 𝓕 f ξ)) = fun ξ => g ξ • F ξ - g ξ • (𝓕 f ξ) := by
    ext ξ; rw [smul_sub]
  rw [hsub, integral_sub hintF hintFf, h1, h2, h3, sub_self]

private noncomputable def fourierPhase (ξ : ℂ) (r θ : ℝ) : ℂ :=
  Complex.exp (((-2 * Real.pi * (r * (ξ.re * Real.cos θ + ξ.im * Real.sin θ))) : ℝ) * Complex.I)

private theorem fourierPhase_eq_fourierChar (ξ : ℂ) (r θ : ℝ) :
    fourierPhase ξ r θ =
      (Real.fourierChar (-inner ℝ (Complex.polarCoord.symm (r, θ)) ξ) : ℂ) := by
  rw [fourierPhase, Real.fourierChar_apply]
  congr 1
  have hinner : inner ℝ (Complex.polarCoord.symm (r, θ)) ξ =
      r * (ξ.re * Real.cos θ + ξ.im * Real.sin θ) := by
    rw [Complex.inner, Complex.polarCoord_symm_apply]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul, mul_one]
    ring
  rw [hinner]
  push_cast
  ring

private theorem norm_fourierPhase (ξ : ℂ) (r θ : ℝ) : ‖fourierPhase ξ r θ‖ = 1 := by
  rw [fourierPhase, Complex.norm_exp_ofReal_mul_I]

private noncomputable def beurlingKernelMult (ε : ℝ) (ξ : ℂ) : ℂ :=
  -(1 / (2 * (Real.pi : ℂ))) *
    ∫ θ in (-Real.pi)..Real.pi,
      (Complex.exp ((-2 : ℂ) * Complex.I * θ) - beurlingMult ξ) * fourierPhase ξ ε θ

private theorem norm_beurlingKernelMult_le (ε : ℝ) (ξ : ℂ) :
    ‖beurlingKernelMult ε ξ‖ ≤ 2 := by
  rw [beurlingKernelMult, norm_mul, norm_neg, one_div, norm_inv, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hle : ‖∫ θ in (-Real.pi)..Real.pi,
      (Complex.exp ((-2 : ℂ) * Complex.I * θ) - beurlingMult ξ) * fourierPhase ξ ε θ‖ ≤
      2 * (Real.pi - -Real.pi) := by
    have hbd : ∀ θ ∈ Set.uIoc (-Real.pi) Real.pi,
        ‖(Complex.exp ((-2 : ℂ) * Complex.I * θ) - beurlingMult ξ) * fourierPhase ξ ε θ‖ ≤ 2 := by
      intro θ _
      rw [norm_mul, norm_fourierPhase, mul_one]
      have h1 : ‖Complex.exp ((-2 : ℂ) * Complex.I * θ)‖ = 1 := by
        rw [show (-2 : ℂ) * Complex.I * θ = ((-2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      calc ‖Complex.exp ((-2 : ℂ) * Complex.I * θ) - beurlingMult ξ‖
          ≤ ‖Complex.exp ((-2 : ℂ) * Complex.I * θ)‖ + ‖beurlingMult ξ‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by linarith [h1, norm_beurlingMult_le_one ξ]
        _ = 2 := by norm_num
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2) hbd
    simpa [abs_of_nonneg (by linarith [Real.pi_pos] : 0 ≤ Real.pi + Real.pi)] using this
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (-Real.pi)..Real.pi, _‖
      ≤ (2 * Real.pi)⁻¹ * (2 * (Real.pi - -Real.pi)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 := by field_simp [Real.pi_ne_zero]; ring

private theorem tendsto_beurlingKernelMult_zero (ξ : ℂ) :
    Tendsto (fun ε : ℝ => beurlingKernelMult ε ξ) (𝓝[Set.Ioi 0] 0) (𝓝 (beurlingMult ξ)) := by
  have hlim : -(1 / (2 * (Real.pi : ℂ))) *
      ∫ θ in (-Real.pi)..Real.pi,
        (Complex.exp ((-2 : ℂ) * Complex.I * θ) - beurlingMult ξ) * (1 : ℂ) = beurlingMult ξ := by
    simp_rw [mul_one]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const]
    rw [integral_exp_neg_two_I_mul_theta, intervalIntegral.integral_const, zero_sub,
      Complex.real_smul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
    ring
  rw [← hlim]
  unfold beurlingKernelMult
  refine Tendsto.const_mul _ ?_
  have heq : ∀ ε : ℝ, ∫ θ in (-Real.pi)..Real.pi,
      (Complex.exp ((-2 : ℂ) * Complex.I * θ) - beurlingMult ξ) * fourierPhase ξ ε θ =
      ∫ θ in Ioc (-Real.pi) Real.pi,
        (Complex.exp ((-2 : ℂ) * Complex.I * θ) - beurlingMult ξ) * fourierPhase ξ ε θ :=
    fun ε => intervalIntegral.integral_of_le (by linarith [Real.pi_pos])
  simp_rw [heq]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2 : ℝ)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun ε => Continuous.aestronglyMeasurable ?_
    unfold fourierPhase; fun_prop
  · refine Eventually.of_forall fun ε => ae_of_all _ fun θ => ?_
    rw [norm_mul, norm_fourierPhase, mul_one]
    have h1 : ‖Complex.exp ((-2 : ℂ) * Complex.I * θ)‖ = 1 := by
      rw [show (-2 : ℂ) * Complex.I * θ = ((-2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    linarith [norm_sub_le (Complex.exp ((-2 : ℂ) * Complex.I * θ)) (beurlingMult ξ),
      norm_beurlingMult_le_one ξ]
  · exact integrableOn_const (by simp)
  · refine ae_of_all _ fun θ => Tendsto.const_mul _ ?_
    have hcont : Continuous (fun ε : ℝ => fourierPhase ξ ε θ) := by unfold fourierPhase; fun_prop
    have h0 : fourierPhase ξ 0 θ = 1 := by simp [fourierPhase]
    rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private theorem tendsto_oscillatory_cos_Icc {a b : ℝ} (hab : a ≤ b)
    (hsin : ∀ θ ∈ Set.Icc a b, Real.sin θ ≠ 0)
    {g g' : ℝ → ℂ} (hg : ∀ θ ∈ Set.Icc a b, HasDerivAt g (g' θ) θ)
    (hg' : ContinuousOn g' (Set.Icc a b)) :
    Tendsto (fun s : ℝ => ∫ θ in a..b, g θ * Complex.exp (((-s * Real.cos θ) : ℝ) * Complex.I))
      atTop (𝓝 0) := by
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun θ hθ =>
    (hg θ hθ).continuousAt.continuousWithinAt
  have hsin_cont : ContinuousOn (fun θ : ℝ => (Real.sin θ : ℂ)) (Set.Icc a b) := by fun_prop
  have hsin_ne : ∀ θ ∈ Set.Icc a b, (Real.sin θ : ℂ) ≠ 0 := fun θ hθ =>
    Complex.ofReal_ne_zero.mpr (hsin θ hθ)
  let u : ℝ → ℂ := fun θ => g θ / (Real.sin θ : ℂ)
  let u' : ℝ → ℂ := fun θ =>
    (g' θ * (Real.sin θ : ℂ) - g θ * (Real.cos θ : ℂ)) / (Real.sin θ : ℂ) ^ 2
  have hu_deriv : ∀ θ ∈ Set.uIcc a b, HasDerivAt u (u' θ) θ := by
    intro θ hθ
    rw [Set.uIcc_of_le hab] at hθ
    have hs : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos θ : ℂ) θ :=
      (Real.hasDerivAt_sin θ).ofReal_comp
    exact (hg θ hθ).div hs (hsin_ne θ hθ)
  have hu'_cont : ContinuousOn u' (Set.Icc a b) := by
    refine ContinuousOn.div ?_ ?_ (fun θ hθ => pow_ne_zero 2 (hsin_ne θ hθ))
    · exact (hg'.mul hsin_cont).sub (hg_cont.mul (by fun_prop))
    · exact hsin_cont.pow 2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu'_cont
  let C : ℝ := ‖u b‖ + ‖u a‖ + M * (b - a)
  have hbound : ∀ s : ℝ, 0 < s →
      ‖∫ θ in a..b, g θ * Complex.exp (((-s * Real.cos θ) : ℝ) * Complex.I)‖ ≤ C / s := by
    intro s hs
    let v : ℝ → ℂ := fun θ => Complex.exp (((-s * Real.cos θ) : ℝ) * Complex.I)
    let v' : ℝ → ℂ := fun θ => ((s : ℂ) * Complex.I * (Real.sin θ : ℂ)) * v θ
    have hv_deriv : ∀ θ ∈ Set.uIcc a b, HasDerivAt v (v' θ) θ := by
      intro θ _
      have hcos : HasDerivAt (fun t : ℝ => -s * Real.cos t) (s * Real.sin θ) θ := by
        simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos θ).const_mul (-s)
      have h1 : HasDerivAt (fun t : ℝ => (((-s * Real.cos t : ℝ) : ℂ) * Complex.I))
          ((s : ℂ) * Complex.I * (Real.sin θ : ℂ)) θ := by
        convert hcos.ofReal_comp.mul_const Complex.I using 1
        push_cast; ring
      have h3 : HasDerivAt v (v θ * ((s : ℂ) * Complex.I * (Real.sin θ : ℂ))) θ := h1.cexp
      convert h3 using 1
      dsimp only [v']; ring
    have huv : ∀ θ ∈ Set.uIcc a b, u θ * v' θ = ((s : ℂ) * Complex.I) * (g θ * v θ) := by
      intro θ hθ
      rw [Set.uIcc_of_le hab] at hθ
      dsimp only [u, v']
      have hne := hsin_ne θ hθ
      field_simp [hne]
    have hint1 : IntervalIntegrable u' volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rwa [Set.uIcc_of_le hab]
    have hint2 : IntervalIntegrable v' volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      dsimp only [v', v]; fun_prop
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      hu_deriv hv_deriv hint1 hint2
    have hlhs : ∫ θ in a..b, u θ * v' θ =
        ((s : ℂ) * Complex.I) * ∫ θ in a..b, g θ * v θ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ hθ => huv θ hθ
    rw [hlhs] at hibp
    have hnorm_si : ‖(s : ℂ) * Complex.I‖ = s := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.le]
    have hmul_le : s * ‖∫ θ in a..b, g θ * v θ‖ ≤ C := by
      rw [← hnorm_si, ← norm_mul, hibp]
      have hv_norm : ∀ θ : ℝ, ‖v θ‖ = 1 := fun θ => Complex.norm_exp_ofReal_mul_I _
      have hint_bd : ‖∫ θ in a..b, u' θ * v θ‖ ≤ M * (b - a) := by
        have hbd : ∀ θ ∈ Set.uIoc a b, ‖u' θ * v θ‖ ≤ M := by
          intro θ hθ
          rw [Set.uIoc_of_le hab] at hθ
          rw [norm_mul, hv_norm, mul_one]
          exact hM θ ⟨hθ.1.le, hθ.2⟩
        have := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using this
      calc ‖u b * v b - u a * v a - ∫ θ in a..b, u' θ * v θ‖
          ≤ ‖u b * v b - u a * v a‖ + ‖∫ θ in a..b, u' θ * v θ‖ := norm_sub_le _ _
        _ ≤ ‖u b * v b‖ + ‖u a * v a‖ + M * (b - a) := by
            linarith [norm_sub_le (u b * v b) (u a * v a)]
        _ = C := by simp [C, hv_norm]
    exact (le_div_iff₀ hs).mpr (by linarith)
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 ((|C| + 1) / ε), fun s hs => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hs)
  have hs2 : (|C| + 1) / ε ≤ s := (le_max_right _ _).trans hs
  rw [dist_zero_right]
  calc ‖∫ θ in a..b, g θ * Complex.exp (((-s * Real.cos θ) : ℝ) * Complex.I)‖
      ≤ C / s := hbound s hs0
    _ ≤ |C| / s := div_le_div_of_nonneg_right (le_abs_self C) hs0.le
    _ < (|C| + 1) / s := div_lt_div_of_pos_right (by linarith) hs0
    _ ≤ ε := (div_le_iff₀ hs0).mpr (by rwa [div_le_iff₀ hε, mul_comm] at hs2)

private theorem tendsto_oscillatory_cos_integral {g g' : ℝ → ℂ}
    (hg : ∀ θ : ℝ, HasDerivAt g (g' θ) θ) (hg' : Continuous g') :
    Tendsto (fun s : ℝ => ∫ θ in (-Real.pi)..Real.pi,
      g θ * Complex.exp (((-s * Real.cos θ) : ℝ) * Complex.I)) atTop (𝓝 0) := by
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun θ => (hg θ).continuousAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
    hg_cont.continuousOn
  have hM0 : 0 ≤ M :=
    le_trans (norm_nonneg (g 0)) (hM 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (Real.pi / 4) (ε / (8 * (M + 1)))
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδpi : δ ≤ Real.pi / 4 := min_le_left _ _
  have hδM : 4 * M * δ ≤ ε / 2 := by
    have h1 : δ ≤ ε / (8 * (M + 1)) := min_le_right _ _
    have h2 : δ * (8 * (M + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  have hsin1 : ∀ θ ∈ Set.Icc (-Real.pi + δ) (-δ), Real.sin θ ≠ 0 := by
    intro θ ⟨h1, h2⟩
    exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne
  have hsin2 : ∀ θ ∈ Set.Icc δ (Real.pi - δ), Real.sin θ ≠ 0 := by
    intro θ ⟨h1, h2⟩
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have ht1 := tendsto_oscillatory_cos_Icc (by linarith [Real.pi_pos]) hsin1
    (fun θ _ => hg θ) hg'.continuousOn
  have ht2 := tendsto_oscillatory_cos_Icc (by linarith [Real.pi_pos]) hsin2
    (fun θ _ => hg θ) hg'.continuousOn
  rw [Metric.tendsto_atTop] at ht1 ht2
  obtain ⟨N1, hN1⟩ := ht1 (ε / 4) (by linarith)
  obtain ⟨N2, hN2⟩ := ht2 (ε / 4) (by linarith)
  refine ⟨max N1 N2, fun s hs => ?_⟩
  rw [dist_zero_right]
  let F : ℝ → ℂ := fun θ => g θ * Complex.exp (((-s * Real.cos θ) : ℝ) * Complex.I)
  have hF_int : ∀ x y : ℝ, IntervalIntegrable F volume x y := fun x y =>
    Continuous.intervalIntegrable (hg_cont.mul (by fun_prop)) x y
  have hsplit : ∫ θ in (-Real.pi)..Real.pi, F θ =
      (∫ θ in (-Real.pi)..(-Real.pi + δ), F θ) +
      (∫ θ in (-Real.pi + δ)..(-δ), F θ) +
      (∫ θ in (-δ)..δ, F θ) +
      (∫ θ in δ..(Real.pi - δ), F θ) +
      (∫ θ in (Real.pi - δ)..Real.pi, F θ) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hF_int (-Real.pi) (-Real.pi + δ)) (hF_int (-Real.pi + δ) (-δ))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hF_int (-Real.pi) (-δ)) (hF_int (-δ) δ)
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      (hF_int (-Real.pi) δ) (hF_int δ (Real.pi - δ))
    have h4 := intervalIntegral.integral_add_adjacent_intervals
      (hF_int (-Real.pi) (Real.pi - δ)) (hF_int (Real.pi - δ) Real.pi)
    rw [← h4, ← h3, ← h2, ← h1]
  have hbd_sub : ∀ x y : ℝ, -Real.pi ≤ x → x ≤ y → y ≤ Real.pi →
      ‖∫ θ in x..y, F θ‖ ≤ M * (y - x) := by
    intro x y hx hxy hy
    have hbd : ∀ θ ∈ Set.uIoc x y, ‖F θ‖ ≤ M := by
      intro θ hθ
      rw [Set.uIoc_of_le hxy] at hθ
      dsimp only [F]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hM θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    simpa [abs_of_nonneg (sub_nonneg.mpr hxy)] using this
  have b1 : ‖∫ θ in (-Real.pi)..(-Real.pi + δ), F θ‖ ≤ M * δ := by
    simpa using hbd_sub (-Real.pi) (-Real.pi + δ) le_rfl (by linarith) (by linarith [Real.pi_pos])
  have b3 : ‖∫ θ in (-δ)..δ, F θ‖ ≤ M * (2 * δ) := by
    simpa [show δ - -δ = 2 * δ by ring] using
      hbd_sub (-δ) δ (by linarith [Real.pi_pos]) (by linarith) (by linarith [Real.pi_pos])
  have b5 : ‖∫ θ in (Real.pi - δ)..Real.pi, F θ‖ ≤ M * δ := by
    simpa using hbd_sub (Real.pi - δ) Real.pi (by linarith [Real.pi_pos]) (by linarith) le_rfl
  have b2 : ‖∫ θ in (-Real.pi + δ)..(-δ), F θ‖ < ε / 4 := by
    simpa [F, dist_zero_right] using hN1 s ((le_max_left _ _).trans hs)
  have b4 : ‖∫ θ in δ..(Real.pi - δ), F θ‖ < ε / 4 := by
    simpa [F, dist_zero_right] using hN2 s ((le_max_right _ _).trans hs)
  rw [hsplit]
  have htri : ‖(∫ θ in (-Real.pi)..(-Real.pi + δ), F θ) +
      (∫ θ in (-Real.pi + δ)..(-δ), F θ) +
      (∫ θ in (-δ)..δ, F θ) +
      (∫ θ in δ..(Real.pi - δ), F θ) +
      (∫ θ in (Real.pi - δ)..Real.pi, F θ)‖ ≤
      ‖∫ θ in (-Real.pi)..(-Real.pi + δ), F θ‖ +
      ‖∫ θ in (-Real.pi + δ)..(-δ), F θ‖ +
      ‖∫ θ in (-δ)..δ, F θ‖ +
      ‖∫ θ in δ..(Real.pi - δ), F θ‖ +
      ‖∫ θ in (Real.pi - δ)..Real.pi, F θ‖ := by
    have t1 := norm_add_le
      ((∫ θ in (-Real.pi)..(-Real.pi + δ), F θ) + (∫ θ in (-Real.pi + δ)..(-δ), F θ) +
       (∫ θ in (-δ)..δ, F θ) + (∫ θ in δ..(Real.pi - δ), F θ))
      (∫ θ in (Real.pi - δ)..Real.pi, F θ)
    have t2 := norm_add_le
      ((∫ θ in (-Real.pi)..(-Real.pi + δ), F θ) + (∫ θ in (-Real.pi + δ)..(-δ), F θ) +
       (∫ θ in (-δ)..δ, F θ))
      (∫ θ in δ..(Real.pi - δ), F θ)
    have t3 := norm_add_le
      ((∫ θ in (-Real.pi)..(-Real.pi + δ), F θ) + (∫ θ in (-Real.pi + δ)..(-δ), F θ))
      (∫ θ in (-δ)..δ, F θ)
    have t4 := norm_add_le
      (∫ θ in (-Real.pi)..(-Real.pi + δ), F θ) (∫ θ in (-Real.pi + δ)..(-δ), F θ)
    linarith
  linarith

private theorem tendsto_beurlingKernelMult_atTop {ξ : ℂ} (hξ : ξ ≠ 0) :
    Tendsto (fun R : ℝ => beurlingKernelMult R ξ) atTop (𝓝 0) := by
  let α : ℝ := Complex.arg ξ
  let ρ : ℝ := ‖ξ‖
  have hρ : 0 < ρ := norm_pos_iff.mpr hξ
  have hξ_re : ξ.re = ρ * Real.cos α := by simp [ρ, α]
  have hξ_im : ξ.im = ρ * Real.sin α := by simp [ρ, α]
  have hphase : ∀ R θ : ℝ, fourierPhase ξ R (θ + α) =
      Complex.exp (((-(2 * Real.pi * ρ * R) * Real.cos θ) : ℝ) * Complex.I) := by
    intro R θ
    rw [fourierPhase]
    congr 2
    have htrig : ξ.re * Real.cos (θ + α) + ξ.im * Real.sin (θ + α) = ρ * Real.cos θ := by
      rw [hξ_re, hξ_im, Real.cos_add, Real.sin_add]
      have hsc := Real.cos_sq_add_sin_sq α
      calc ρ * Real.cos α * (Real.cos θ * Real.cos α - Real.sin θ * Real.sin α) +
            ρ * Real.sin α * (Real.sin θ * Real.cos α + Real.cos θ * Real.sin α)
          = ρ * Real.cos θ * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
        _ = ρ * Real.cos θ := by rw [hsc, mul_one]
    rw [htrig]
    push_cast
    ring
  let g : ℝ → ℂ := fun θ =>
    Complex.exp ((-2 : ℂ) * Complex.I * (θ + α)) - beurlingMult ξ
  let g' : ℝ → ℂ := fun θ =>
    ((-2 : ℂ) * Complex.I) * Complex.exp ((-2 : ℂ) * Complex.I * (θ + α))
  have hg : ∀ θ : ℝ, HasDerivAt g (g' θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun t : ℝ => (-2 : ℂ) * Complex.I * ((t : ℂ) + (α : ℂ)))
        ((-2 : ℂ) * Complex.I) θ := by
      have := (Complex.ofRealCLM.hasDerivAt (x := θ)).add_const (α : ℂ)
      simpa using this.const_mul ((-2 : ℂ) * Complex.I)
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((-2 : ℂ) * Complex.I * ((t : ℂ) + (α : ℂ))))
        (Complex.exp ((-2 : ℂ) * Complex.I * ((θ : ℂ) + (α : ℂ))) * ((-2 : ℂ) * Complex.I)) θ :=
      (Complex.hasDerivAt_exp _).comp θ h1
    convert h2.sub_const (beurlingMult ξ) using 1
    dsimp only [g']; ring
  have hg' : Continuous g' := by dsimp only [g']; fun_prop
  have hshift : ∀ R : ℝ,
      ∫ θ in (-Real.pi)..Real.pi,
        (Complex.exp ((-2 : ℂ) * Complex.I * θ) - beurlingMult ξ) * fourierPhase ξ R θ =
      ∫ θ in (-Real.pi)..Real.pi,
        g θ * Complex.exp (((-(2 * Real.pi * ρ * R) * Real.cos θ) : ℝ) * Complex.I) := by
    intro R
    let H : ℝ → ℂ := fun θ =>
      (Complex.exp ((-2 : ℂ) * Complex.I * θ) - beurlingMult ξ) * fourierPhase ξ R θ
    have hper : Function.Periodic H (2 * Real.pi) := by
      intro θ
      dsimp only [H, fourierPhase]
      have he1 : Complex.exp ((-2 : ℂ) * Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
          Complex.exp ((-2 : ℂ) * Complex.I * θ) := by
        rw [show (-2 : ℂ) * Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
            (-2 : ℂ) * Complex.I * θ + (-2 : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add]
        have h2 : Complex.exp ((-2 : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
          rw [show (-2 : ℂ) * (2 * Real.pi * Complex.I) = (-2 : ℤ) * (2 * Real.pi * Complex.I) by
            push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
        rw [h2, mul_one]
      have hc : Real.cos (θ + 2 * Real.pi) = Real.cos θ := Real.cos_add_two_pi θ
      have hs : Real.sin (θ + 2 * Real.pi) = Real.sin θ := Real.sin_add_two_pi θ
      rw [he1, hc, hs]
    have hcontH : Continuous H := by dsimp only [H, fourierPhase]; fun_prop
    calc ∫ θ in (-Real.pi)..Real.pi, H θ
        = ∫ θ in (-Real.pi + α)..(Real.pi + α), H θ := by
            have := hper.intervalIntegral_add_eq (-Real.pi + α) (-Real.pi)
            simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring,
              show -Real.pi + α + 2 * Real.pi = Real.pi + α by ring] using this.symm
      _ = ∫ θ in (-Real.pi)..Real.pi, H (θ + α) :=
            (intervalIntegral.integral_comp_add_right H α).symm
      _ = ∫ θ in (-Real.pi)..Real.pi,
            g θ * Complex.exp (((-(2 * Real.pi * ρ * R) * Real.cos θ) : ℝ) * Complex.I) := by
            refine intervalIntegral.integral_congr fun θ _ => ?_
            dsimp only [H, g]
            rw [hphase R θ]
            push_cast
            rfl
  unfold beurlingKernelMult
  simp_rw [hshift]
  have hmul : Tendsto (fun R : ℝ => 2 * Real.pi * ρ * R) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) tendsto_id
  have ht := (tendsto_oscillatory_cos_integral hg hg').comp hmul
  simpa using ht.const_mul (-(1 / (2 * (Real.pi : ℂ))))

private theorem fourier_beurlingKernelAnn {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R)
    {ξ : ℂ} (hξ : ξ ≠ 0) :
    𝓕 (beurlingKernelAnn ε R) ξ = beurlingKernelMult ε ξ - beurlingKernelMult R ξ := by
  rw [Real.fourier_eq]
  have h1 : (fun w : ℂ => (Real.fourierChar (-inner ℝ w ξ) : ℂ) • beurlingKernelAnn ε R w) =
      Set.indicator {w : ℂ | ε < ‖w‖ ∧ ‖w‖ < R}
        (fun w => (Real.fourierChar (-inner ℝ w ξ) : ℂ) * (-(1 / (Real.pi : ℂ)) / w ^ 2)) := by
    ext w
    by_cases hw : ε < ‖w‖ ∧ ‖w‖ < R
    · have hwm : w ∈ {w : ℂ | ε < ‖w‖ ∧ ‖w‖ < R} := hw
      simp only [beurlingKernelAnn, hw, and_self, ↓reduceIte, indicator_of_mem hwm, smul_eq_mul]
    · have hwnm : w ∉ {w : ℂ | ε < ‖w‖ ∧ ‖w‖ < R} := hw
      simp [beurlingKernelAnn, hw]
  change ∫ w : ℂ, (Real.fourierChar (-inner ℝ w ξ) : ℂ) • beurlingKernelAnn ε R w = _
  rw [h1, ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  let I_int : ℝ → ℝ → ℂ := fun r θ =>
    -(1 / (Real.pi : ℂ)) * (r : ℂ)⁻¹ * Complex.exp ((-2 : ℂ) * Complex.I * θ) *
      fourierPhase ξ r θ
  have hprod_eq : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 • Set.indicator {w : ℂ | ε < ‖w‖ ∧ ‖w‖ < R}
        (fun w => (Real.fourierChar (-inner ℝ w ξ) : ℂ) * (-(1 / (Real.pi : ℂ)) / w ^ 2))
        (Complex.polarCoord.symm p) =
      ∫ p in Ioo ε R ×ˢ Ioo (-Real.pi) Real.pi, I_int p.1 p.2 := by
    have hsub : Ioo ε R ×ˢ Ioo (-Real.pi) Real.pi ⊆ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi :=
      Set.prod_mono (fun r hr => hε.trans hr.1) Subset.rfl
    rw [← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine integral_congr_ae (ae_of_all _ fun ⟨r, θ⟩ => ?_)
    by_cases hθ : θ ∈ Ioo (-Real.pi) Real.pi
    · by_cases hr : r ∈ Ioo ε R
      · have hr0 : r ∈ Ioi (0 : ℝ) := hε.trans hr.1
        have hp1 : (r, θ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := ⟨hr0, hθ⟩
        have hp2 : (r, θ) ∈ Ioo ε R ×ˢ Ioo (-Real.pi) Real.pi := ⟨hr, hθ⟩
        have hsymm : Complex.polarCoord.symm (r, θ) ∈ {w : ℂ | ε < ‖w‖ ∧ ‖w‖ < R} := by
          simpa [Complex.norm_polarCoord_symm, abs_of_pos hr0] using hr
        rw [indicator_of_mem hp1, indicator_of_mem hp2, indicator_of_mem hsymm]
        rw [← fourierPhase_eq_fourierChar, polarCoord_symm_eq_mul_exp, Complex.real_smul]
        dsimp only [I_int]
        have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
        rw [mul_pow, ← Complex.exp_nat_mul]
        have hexp : (Complex.exp ((2 : ℕ) * ((θ : ℂ) * Complex.I)))⁻¹ =
            Complex.exp ((-2 : ℂ) * Complex.I * θ) := by
          rw [← Complex.exp_neg]; congr 1; push_cast; ring
        rw [div_eq_mul_inv, mul_inv, hexp]
        field_simp [hrne]
      · have hp2 : (r, θ) ∉ Ioo ε R ×ˢ Ioo (-Real.pi) Real.pi := fun h => hr h.1
        rw [indicator_of_notMem hp2]
        by_cases hr0 : r ∈ Ioi (0 : ℝ)
        · have hp1 : (r, θ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := ⟨hr0, hθ⟩
          have hnsymm : Complex.polarCoord.symm (r, θ) ∉ {w : ℂ | ε < ‖w‖ ∧ ‖w‖ < R} := by
            simpa [Complex.norm_polarCoord_symm, abs_of_pos hr0] using hr
          rw [indicator_of_mem hp1, indicator_of_notMem hnsymm, smul_zero]
        · have hp1 : (r, θ) ∉ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := fun h => hr0 h.1
          rw [indicator_of_notMem hp1]
    · have hp1 : (r, θ) ∉ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := fun h => hθ h.2
      have hp2 : (r, θ) ∉ Ioo ε R ×ˢ Ioo (-Real.pi) Real.pi := fun h => hθ h.2
      rw [indicator_of_notMem hp1, indicator_of_notMem hp2]
  rw [hprod_eq]
  -- Core 1D radial + angular divergence identity:
  -- I_int r θ = (1 / (2π)) * (∂_r F(r, θ) + ∂_θ G(r, θ))
  let F : ℝ → ℝ → ℂ := fun r θ =>
    (Complex.exp ((-2 : ℂ) * Complex.I * θ) - beurlingMult ξ) * fourierPhase ξ r θ
  let Fr : ℝ → ℝ → ℂ := fun r θ =>
    F r θ * ((-2 * (Real.pi : ℂ) * Complex.I) * ((ξ.re * Real.cos θ + ξ.im * Real.sin θ : ℝ) : ℂ))
  let G : ℝ → ℝ → ℂ := fun r θ =>
    -(Complex.I / (r : ℂ)) * (Complex.exp ((-2 : ℂ) * Complex.I * θ) + beurlingMult ξ) *
      fourierPhase ξ r θ
  let Gθ : ℝ → ℝ → ℂ := fun r θ =>
    -(Complex.I / (r : ℂ)) *
      (((-2 : ℂ) * Complex.I) * Complex.exp ((-2 : ℂ) * Complex.I * θ)) * fourierPhase ξ r θ +
    -(Complex.I / (r : ℂ)) * (Complex.exp ((-2 : ℂ) * Complex.I * θ) + beurlingMult ξ) *
      (fourierPhase ξ r θ *
        ((-2 * (Real.pi : ℂ) * Complex.I) *
          ((r * (-ξ.re * Real.sin θ + ξ.im * Real.cos θ) : ℝ) : ℂ)))
  have halg : ∀ r θ : ℝ, 0 < r →
      (1 / (2 * (Real.pi : ℂ))) * (Fr r θ + Gθ r θ) = I_int r θ := by
    intro r θ hr
    have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hbm : beurlingMult ξ = starRingEnd ℂ ξ / ξ := by simp [beurlingMult, hξ]
    have h1 : ((ξ.re * Real.cos θ + ξ.im * Real.sin θ : ℝ) : ℂ) =
        (1 / 2 : ℂ) * (ξ * Complex.exp (-(θ : ℂ) * Complex.I) +
          starRingEnd ℂ ξ * Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      apply Complex.ext
      · simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
      · simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
    have h2 : ((-ξ.re * Real.sin θ + ξ.im * Real.cos θ : ℝ) : ℂ) =
        (1 / (2 * Complex.I)) * (ξ * Complex.exp (-(θ : ℂ) * Complex.I) -
          starRingEnd ℂ ξ * Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hI)
      apply Complex.ext
      · simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      · simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
    have hexp_mul1 : Complex.exp ((-2 : ℂ) * Complex.I * θ) *
        Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (-(θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    dsimp only [Fr, Gθ, F, I_int]
    rw [hbm, Complex.ofReal_mul (r : ℝ), h1, h2]
    have hE1 : Complex.exp (-(θ : ℂ) * Complex.I) = (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    have hE2 : Complex.exp ((-2 : ℂ) * Complex.I * θ) =
        ((Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)⁻¹ := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring
    rw [hE1, hE2]
    have hEne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hrne, hpi, hξ, Complex.I_ne_zero, hEne]
    ring_nf
    simp [Complex.I_sq]
  have hFr_cont : ContinuousOn (fun p : ℝ × ℝ => (1 / (2 * (Real.pi : ℂ))) * Fr p.1 p.2)
      (Icc ε R ×ˢ Icc (-Real.pi) Real.pi) := by
    dsimp only [Fr, F, fourierPhase]; fun_prop
  have hGθ_cont : ContinuousOn (fun p : ℝ × ℝ => (1 / (2 * (Real.pi : ℂ))) * Gθ p.1 p.2)
      (Icc ε R ×ˢ Icc (-Real.pi) Real.pi) := by
    dsimp only [Gθ, fourierPhase]
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.add ?_ ?_)
    · refine ContinuousOn.mul (ContinuousOn.mul ?_ (by fun_prop)) (by fun_prop)
      refine ContinuousOn.neg (ContinuousOn.div continuousOn_const (by fun_prop) ?_)
      rintro ⟨r, θ⟩ ⟨⟨hr1, _⟩, _⟩
      exact Complex.ofReal_ne_zero.mpr (hε.trans_le hr1).ne'
    · refine ContinuousOn.mul (ContinuousOn.mul ?_ (by fun_prop)) (by fun_prop)
      refine ContinuousOn.neg (ContinuousOn.div continuousOn_const (by fun_prop) ?_)
      rintro ⟨r, θ⟩ ⟨⟨hr1, _⟩, _⟩
      exact Complex.ofReal_ne_zero.mpr (hε.trans_le hr1).ne'
  have hint_Fr : IntegrableOn (fun p : ℝ × ℝ => (1 / (2 * (Real.pi : ℂ))) * Fr p.1 p.2)
      (Ioo ε R ×ˢ Ioo (-Real.pi) Real.pi) :=
    (hFr_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hint_Gθ : IntegrableOn (fun p : ℝ × ℝ => (1 / (2 * (Real.pi : ℂ))) * Gθ p.1 p.2)
      (Ioo ε R ×ˢ Ioo (-Real.pi) Real.pi) :=
    (hGθ_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hcongr_int : ∫ p in Ioo ε R ×ˢ Ioo (-Real.pi) Real.pi, I_int p.1 p.2 =
      (∫ p in Ioo ε R ×ˢ Ioo (-Real.pi) Real.pi, (1 / (2 * (Real.pi : ℂ))) * Fr p.1 p.2) +
      ∫ p in Ioo ε R ×ˢ Ioo (-Real.pi) Real.pi, (1 / (2 * (Real.pi : ℂ))) * Gθ p.1 p.2 := by
    rw [← integral_add hint_Fr hint_Gθ]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
    rw [← mul_add, halg p.1 p.2 (hε.trans hp.1.1)]
  rw [hcongr_int]
  -- Second double integral vanishes because G(r, π) = G(r, -π)
  have hG_zero : ∫ p in Ioo ε R ×ˢ Ioo (-Real.pi) Real.pi,
      (1 / (2 * (Real.pi : ℂ))) * Gθ p.1 p.2 = 0 := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _
      (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    change ∫ θ in Ioo (-Real.pi) Real.pi, (1 / (2 * (Real.pi : ℂ))) * Gθ r θ = 0
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hGd : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt (G r) (Gθ r θ) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => Complex.exp ((-2 : ℂ) * Complex.I * t) + beurlingMult ξ)
          (((-2 : ℂ) * Complex.I) * Complex.exp ((-2 : ℂ) * Complex.I * θ)) θ := by
        have ha : HasDerivAt (fun t : ℝ => (-2 : ℂ) * Complex.I * (t : ℂ))
            ((-2 : ℂ) * Complex.I) θ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((-2 : ℂ) * Complex.I)
        convert ha.cexp.add_const (beurlingMult ξ) using 1
        ring
      have h2 : HasDerivAt (fun t : ℝ => fourierPhase ξ r t)
          (fourierPhase ξ r θ *
            ((-2 * (Real.pi : ℂ) * Complex.I) *
              ((r * (-ξ.re * Real.sin θ + ξ.im * Real.cos θ) : ℝ) : ℂ))) θ := by
        have htr : HasDerivAt (fun t : ℝ =>
            -2 * Real.pi * (r * (ξ.re * Real.cos t + ξ.im * Real.sin t)))
            (-2 * Real.pi * (r * (-ξ.re * Real.sin θ + ξ.im * Real.cos θ))) θ := by
          have hc := (Real.hasDerivAt_cos θ).const_mul ξ.re
          have hs := (Real.hasDerivAt_sin θ).const_mul ξ.im
          convert ((hc.add hs).const_mul r).const_mul (-2 * Real.pi) using 1
          ring
        have hcomp := htr.ofReal_comp.mul_const Complex.I
        refine hcomp.cexp.congr_deriv ?_
        change fourierPhase ξ r θ *
            (↑(-2 * Real.pi * (r * (-ξ.re * Real.sin θ + ξ.im * Real.cos θ))) * Complex.I) = _
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
        ring
      have hmul := (h1.const_mul (-(Complex.I / (r : ℂ)))).mul h2
      exact hmul.congr_deriv rfl
    have hG_int : IntervalIntegrable (Gθ r) volume (-Real.pi) Real.pi := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
      intro θ hθ
      have := hGθ_cont (r, θ) ⟨⟨hr.1.le, hr.2.le⟩, hθ⟩
      have hc : ContinuousWithinAt (fun t => (1 / (2 * (Real.pi : ℂ))) * Gθ r t)
          (Set.Icc (-Real.pi) Real.pi) θ :=
        this.comp (Continuous.continuousWithinAt (continuous_const.prodMk continuous_id))
          (fun t ht => ⟨⟨hr.1.le, hr.2.le⟩, ht⟩)
      have hmul := hc.const_mul (2 * (Real.pi : ℂ))
      convert hmul using 1
      ext t
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd hG_int]
    have hper : G r Real.pi = G r (-Real.pi) := by
      dsimp only [G, fourierPhase]
      have he : Complex.exp ((-2 : ℂ) * Complex.I * Real.pi) =
          Complex.exp ((-2 : ℂ) * Complex.I * (-Real.pi : ℝ)) := by
        rw [show (-2 : ℂ) * Complex.I * (Real.pi : ℂ) = -(2 * Real.pi * Complex.I) by ring,
          show (-2 : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by
            push_cast; ring,
          Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
      rw [he, Real.cos_neg, Real.sin_neg, Real.sin_pi, neg_zero]
    rw [hper, sub_self, mul_zero]
  rw [hG_zero, add_zero]
  -- First double integral via Fubini + 1D FTC in r
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _
    (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])]
  have hinner_r : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
      ∫ r in Ioo ε R, (1 / (2 * (Real.pi : ℂ))) * Fr r θ =
        (1 / (2 * (Real.pi : ℂ))) * (F R θ - F ε θ) := by
    intro θ _
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hεR.le]
    have hFd : ∀ r ∈ Set.uIcc ε R, HasDerivAt (fun t => F t θ) (Fr r θ) r := by
      intro r _
      have hlin : HasDerivAt (fun t : ℝ =>
          -2 * Real.pi * (t * (ξ.re * Real.cos θ + ξ.im * Real.sin θ)))
          (-2 * Real.pi * (ξ.re * Real.cos θ + ξ.im * Real.sin θ)) r := by
        simpa using ((hasDerivAt_id r).mul_const _).const_mul (-2 * Real.pi)
      have hcomp := hlin.ofReal_comp.mul_const Complex.I
      refine (hcomp.cexp.const_mul
        (Complex.exp ((-2 : ℂ) * Complex.I * θ) - beurlingMult ξ)).congr_deriv ?_
      change (Complex.exp ((-2 : ℂ) * Complex.I * θ) - beurlingMult ξ) *
        (fourierPhase ξ r θ *
          (↑(-2 * Real.pi * (ξ.re * Real.cos θ + ξ.im * Real.sin θ)) * Complex.I)) = Fr r θ
      dsimp only [Fr, F]
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
      ring
    have hFi : IntervalIntegrable (fun r => Fr r θ) volume ε R :=
      Continuous.intervalIntegrable (by dsimp only [Fr, F, fourierPhase]; fun_prop) ε R
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd hFi]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner_r, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  rw [intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by dsimp only [F, fourierPhase]; fun_prop) _ _)
    (Continuous.intervalIntegrable (by dsimp only [F, fourierPhase]; fun_prop) _ _)]
  unfold beurlingKernelMult
  dsimp only [F]
  ring

private theorem beurlingKernelAnn_integrable {ε R : ℝ} (hε : 0 < ε) :
    Integrable (beurlingKernelAnn ε R) volume := by
  have hs := measurableSet_annulus ε R
  have heq : beurlingKernelAnn ε R =
      Set.indicator {w : ℂ | ε < ‖w‖ ∧ ‖w‖ < R} (fun w => -(1 / (Real.pi : ℂ)) / w ^ 2) := by
    ext w; by_cases hw : ε < ‖w‖ ∧ ‖w‖ < R
    · simp [beurlingKernelAnn, hw]
    · simp [beurlingKernelAnn, hw]
  rw [heq, integrable_indicator_iff hs]
  have hvol : volume {w : ℂ | ε < ‖w‖ ∧ ‖w‖ < R} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (t := Metric.ball (0 : ℂ) R) fun w hw => ?_)
    · rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (by simp) (by simp)
    · simpa [Metric.mem_ball, dist_eq_norm] using hw.2
  refine (integrableOn_const hvol (C := (Real.pi * ε ^ 2)⁻¹)).mono' ?_ ?_
  · have hinv : Measurable (fun w : ℂ => (w ^ 2)⁻¹) := by fun_prop
    have : (fun w : ℂ => -(1 / (Real.pi : ℂ)) / w ^ 2) =
        fun w => -(1 / (Real.pi : ℂ)) * (w ^ 2)⁻¹ := by ext w; rw [div_eq_mul_inv]
    rw [this]
    exact (measurable_const.mul hinv).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hs] with w hw
    rw [norm_div, norm_neg, one_div, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, norm_pow, div_eq_mul_inv, ← mul_inv]
    exact inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hw.1.le 2) Real.pi_pos.le)

private noncomputable def convAnn (ε R : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ u, beurlingKernelAnn ε R u * f (z - u)

private theorem convAnn_integrable_and_memLp_two {ε R : ℝ} (hε : 0 < ε) (φ : 𝓢(ℂ, ℂ)) :
    Integrable (convAnn ε R φ) volume ∧ MemLp (convAnn ε R φ) 2 volume := by
  have hK := beurlingKernelAnn_integrable (R := R) hε
  have hprod : Integrable (fun p : ℂ × ℂ => beurlingKernelAnn ε R p.2 * φ (p.1 - p.2))
      (volume.prod volume) := by
    have hprod0 : Integrable (fun p : ℂ × ℂ => beurlingKernelAnn ε R p.2 * φ p.1)
        (volume.prod volume) :=
      ((φ.integrable (μ := (volume : Measure ℂ))).mul_prod hK).congr
        (ae_of_all _ fun p => mul_comm _ _)
    exact (measurePreserving_sub_prod (volume : Measure ℂ) volume).integrable_comp_of_integrable
      hprod0
  have hint : Integrable (convAnn ε R φ) volume := hprod.integral_prod_left
  obtain ⟨M, _, hM⟩ := φ.decay 0 0
  have hbdd : ∀ z : ℂ, ‖convAnn ε R φ z‖ ≤ M * ∫ u, ‖beurlingKernelAnn ε R u‖ := by
    intro z
    calc ‖∫ u, beurlingKernelAnn ε R u * φ (z - u)‖
        ≤ ∫ u, ‖beurlingKernelAnn ε R u * φ (z - u)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u, ‖beurlingKernelAnn ε R u‖ * M := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (hK.norm.mul_const M) (ae_of_all _ fun u => ?_)
          dsimp only
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (by simpa using hM (z - u)) (norm_nonneg _)
      _ = M * ∫ u, ‖beurlingKernelAnn ε R u‖ := by rw [integral_mul_const, mul_comm]
  have hmem2 : MemLp (convAnn ε R φ) 2 volume := by
    let B : ℝ := M * ∫ u, ‖beurlingKernelAnn ε R u‖
    have hsq : Integrable (fun z => ‖convAnn ε R φ z‖ ^ 2) volume := by
      refine (hint.norm.const_mul B).mono' (hint.aestronglyMeasurable.norm.pow 2) ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (hbdd z) (norm_nonneg _)
    exact (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr hsq
  exact ⟨hint, hmem2⟩

private theorem fourier_convAnn {ε R : ℝ} (hε : 0 < ε) (φ : 𝓢(ℂ, ℂ)) (ξ : ℂ) :
    𝓕 (convAnn ε R φ) ξ = 𝓕 (beurlingKernelAnn ε R) ξ * 𝓕 (φ : ℂ → ℂ) ξ := by
  have hK := beurlingKernelAnn_integrable (R := R) hε
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
  have hchar : ∀ z u : ℂ, (Real.fourierChar (-inner ℝ z ξ) : ℂ) =
      (Real.fourierChar (-inner ℝ u ξ) : ℂ) * (Real.fourierChar (-inner ℝ (z - u) ξ) : ℂ) := by
    intro z u
    have hadd : -inner ℝ z ξ = -inner ℝ u ξ + -inner ℝ (z - u) ξ := by
      rw [inner_sub_left]; ring
    rw [hadd, AddChar.map_add_eq_mul, Circle.coe_mul]
  have hprod : Integrable (fun p : ℂ × ℂ =>
      (Real.fourierChar (-inner ℝ p.1 ξ) : ℂ) * (beurlingKernelAnn ε R p.2 * φ (p.1 - p.2)))
      (volume.prod volume) := by
    have hbase : Integrable (fun p : ℂ × ℂ => beurlingKernelAnn ε R p.2 * φ (p.1 - p.2))
        (volume.prod volume) := by
      have hprod0 : Integrable (fun p : ℂ × ℂ => beurlingKernelAnn ε R p.2 * φ p.1)
          (volume.prod volume) :=
        ((φ.integrable (μ := (volume : Measure ℂ))).mul_prod hK).congr
          (ae_of_all _ fun p => mul_comm _ _)
      exact (measurePreserving_sub_prod (volume : Measure ℂ) volume).integrable_comp_of_integrable
        hprod0
    refine hbase.mono ?_ ?_
    · have hcont : Continuous (fun p : ℂ × ℂ => (Real.fourierChar (-inner ℝ p.1 ξ) : ℂ)) :=
        (continuous_induced_dom.comp Real.continuous_fourierChar).comp
          (continuous_neg.comp (continuous_inner.comp (continuous_fst.prodMk continuous_const)))
      exact hcont.aestronglyMeasurable.mul hbase.aestronglyMeasurable
    · filter_upwards with p
      rw [norm_mul, Circle.norm_coe, one_mul]
  calc ∫ z, (Real.fourierChar (-inner ℝ z ξ) : ℂ) • convAnn ε R φ z
      = ∫ z, ∫ u, (Real.fourierChar (-inner ℝ z ξ) : ℂ) *
          (beurlingKernelAnn ε R u * φ (z - u)) := by
          congr 1; ext z
          dsimp only [convAnn]
          rw [smul_eq_mul, ← integral_const_mul]
    _ = ∫ u, ∫ z, (Real.fourierChar (-inner ℝ z ξ) : ℂ) *
          (beurlingKernelAnn ε R u * φ (z - u)) := integral_integral_swap hprod
    _ = ∫ u, ((Real.fourierChar (-inner ℝ u ξ) : ℂ) • beurlingKernelAnn ε R u) *
          ∫ z, (Real.fourierChar (-inner ℝ (z - u) ξ) : ℂ) • φ (z - u) := by
          congr 1; ext u
          rw [← integral_const_mul]
          congr 1; ext z
          rw [hchar z u, smul_eq_mul, smul_eq_mul]
          ring
    _ = ∫ u, ((Real.fourierChar (-inner ℝ u ξ) : ℂ) • beurlingKernelAnn ε R u) *
          ∫ v, (Real.fourierChar (-inner ℝ v ξ) : ℂ) • φ v := by
          congr 1; ext u
          congr 1
          exact integral_sub_right_eq_self (fun v => (Real.fourierChar (-inner ℝ v ξ) : ℂ) • φ v) u
    _ = (∫ u, (Real.fourierChar (-inner ℝ u ξ) : ℂ) • beurlingKernelAnn ε R u) *
          ∫ v, (Real.fourierChar (-inner ℝ v ξ) : ℂ) • φ v :=
          integral_mul_const _ _

private theorem measurable_beurlingKernelMult (ε : ℝ) : Measurable (beurlingKernelMult ε) := by
  have hsplit : beurlingKernelMult ε = fun ξ : ℂ =>
      -(1 / (2 * (Real.pi : ℂ))) *
        ((∫ θ in (-Real.pi)..Real.pi,
            Complex.exp ((-2 : ℂ) * Complex.I * θ) * fourierPhase ξ ε θ) -
          beurlingMult ξ * (∫ θ in (-Real.pi)..Real.pi, fourierPhase ξ ε θ)) := by
    ext ξ
    unfold beurlingKernelMult
    congr 1
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by unfold fourierPhase; fun_prop) _ _)
      (Continuous.intervalIntegrable (by unfold fourierPhase; fun_prop) _ _),
      intervalIntegral.integral_const_mul]
  rw [hsplit]
  have hcont1 : Continuous (fun ξ : ℂ =>
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp ((-2 : ℂ) * Complex.I * θ) * fourierPhase ξ ε θ) := by
    have heq : (fun ξ : ℂ => ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp ((-2 : ℂ) * Complex.I * θ) * fourierPhase ξ ε θ) =
        fun ξ => ∫ θ in Ioc (-Real.pi) Real.pi,
          Complex.exp ((-2 : ℂ) * Complex.I * θ) * fourierPhase ξ ε θ := by
      ext ξ; exact intervalIntegral.integral_of_le (by linarith [Real.pi_pos])
    rw [heq]
    refine continuous_of_dominated
      (bound := fun _ : ℝ => (1 : ℝ)) ?_ ?_
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) ?_
    · intro ξ; exact Continuous.aestronglyMeasurable (by unfold fourierPhase; fun_prop)
    · intro ξ; refine ae_of_all _ fun θ => ?_
      rw [norm_mul, norm_fourierPhase, mul_one,
        show (-2 : ℂ) * Complex.I * θ = ((-2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    · refine ae_of_all _ fun θ => ?_
      unfold fourierPhase; fun_prop
  have hcont2 : Continuous (fun ξ : ℂ => ∫ θ in (-Real.pi)..Real.pi, fourierPhase ξ ε θ) := by
    have heq : (fun ξ : ℂ => ∫ θ in (-Real.pi)..Real.pi, fourierPhase ξ ε θ) =
        fun ξ => ∫ θ in Ioc (-Real.pi) Real.pi, fourierPhase ξ ε θ := by
      ext ξ; exact intervalIntegral.integral_of_le (by linarith [Real.pi_pos])
    rw [heq]
    refine continuous_of_dominated
      (bound := fun _ : ℝ => (1 : ℝ)) ?_ ?_
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) ?_
    · intro ξ; exact Continuous.aestronglyMeasurable (by unfold fourierPhase; fun_prop)
    · intro ξ; refine ae_of_all _ fun θ => by rw [norm_fourierPhase]
    · refine ae_of_all _ fun θ => ?_
      unfold fourierPhase; fun_prop
  exact measurable_const.mul (hcont1.measurable.sub (measurable_beurlingMult.mul hcont2.measurable))

private theorem beurlingTrunc_L2_of_schwartz (φ : 𝓢(ℂ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ hmem : MemLp (beurlingTrunc ε φ) 2 volume,
      ((𝓕 (hmem.toLp (beurlingTrunc ε φ)) : Lp (α := ℂ) ℂ 2 volume) : ℂ → ℂ) =ᵐ[volume]
        fun ξ => beurlingKernelMult ε ξ * 𝓕 (φ : ℂ → ℂ) ξ := by
  have hFφ_mem : MemLp (𝓕 (φ : ℂ → ℂ)) 2 volume := by
    simpa [SchwartzMap.fourier_coe] using (𝓕 φ).memLp 2 volume
  have hmult_mem : MemLp (fun ξ => beurlingKernelMult ε ξ * 𝓕 (φ : ℂ → ℂ) ξ) 2 volume := by
    refine (hFφ_mem.const_mul (2 : ℂ)).mono ?_ ?_
    · exact (measurable_beurlingKernelMult ε).aestronglyMeasurable.mul
        hFφ_mem.aestronglyMeasurable
    · filter_upwards with ξ
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_right (norm_beurlingKernelMult_le ε ξ) (norm_nonneg _)
  let Mlp : Lp (α := ℂ) ℂ 2 volume := (Lp.fourierTransformₗᵢ ℂ ℂ).symm (hmult_mem.toLp _)
  let Rseq : ℕ → ℝ := fun n => ε + (n : ℝ) + 1
  have hRgt : ∀ n : ℕ, ε < Rseq n := fun n => by dsimp [Rseq]; linarith
  have hconv_mem : ∀ n : ℕ, Integrable (convAnn ε (Rseq n) φ) volume ∧
      MemLp (convAnn ε (Rseq n) φ) 2 volume := fun n =>
    convAnn_integrable_and_memLp_two hε φ
  have hconv_tendsto_L2 : Tendsto (fun n : ℕ => ((hconv_mem n).2.toLp (convAnn ε (Rseq n) φ)))
      atTop (𝓝 Mlp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : ∀ n : ℕ,
        ‖(hconv_mem n).2.toLp (convAnn ε (Rseq n) φ) - Mlp‖ =
          Real.sqrt (∫ ξ, ‖beurlingKernelMult (Rseq n) ξ * 𝓕 (φ : ℂ → ℂ) ξ‖ ^ 2) := by
      intro n
      have hpl : ‖(hconv_mem n).2.toLp (convAnn ε (Rseq n) φ) - Mlp‖ =
          ‖𝓕 ((hconv_mem n).2.toLp (convAnn ε (Rseq n) φ)) - hmult_mem.toLp _‖ := by
        rw [← Lp.norm_fourier_eq]
        change ‖Lp.fourierTransformₗᵢ ℂ ℂ ((hconv_mem n).2.toLp (convAnn ε (Rseq n) φ) - Mlp)‖ = _
        rw [map_sub]
        congr 2
        exact (Lp.fourierTransformₗᵢ ℂ ℂ).apply_symm_apply _
      rw [hpl, Lp.norm_def]
      have hdiff_ae : ((𝓕 ((hconv_mem n).2.toLp (convAnn ε (Rseq n) φ)) - hmult_mem.toLp _ :
          Lp (α := ℂ) ℂ 2 volume) : ℂ → ℂ) =ᵐ[volume]
          fun ξ => -(beurlingKernelMult (Rseq n) ξ * 𝓕 (φ : ℂ → ℂ) ξ) := by
        have hne : ∀ᵐ ξ : ℂ ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
        filter_upwards [Lp.coeFn_sub (𝓕 ((hconv_mem n).2.toLp (convAnn ε (Rseq n) φ)))
            (hmult_mem.toLp _),
          fourier_toLp_two_ae_eq_fourier (hconv_mem n).1 (hconv_mem n).2,
          hmult_mem.coeFn_toLp, hne] with ξ hsub hF hM hξ
        simp only [Pi.sub_apply] at hsub ⊢
        rw [hsub, hF, hM, fourier_convAnn hε φ ξ, fourier_beurlingKernelAnn hε (hRgt n) hξ]
        ring
      have hmeas_g : AEStronglyMeasurable
          (fun ξ => beurlingKernelMult (Rseq n) ξ * 𝓕 (φ : ℂ → ℂ) ξ) volume :=
        (measurable_beurlingKernelMult (Rseq n)).aestronglyMeasurable.mul
          hFφ_mem.aestronglyMeasurable
      have hel : eLpNorm ((𝓕 ((hconv_mem n).2.toLp (convAnn ε (Rseq n) φ)) - hmult_mem.toLp _ :
          Lp (α := ℂ) ℂ 2 volume) : ℂ → ℂ) 2 volume =
          eLpNorm (fun ξ => beurlingKernelMult (Rseq n) ξ * 𝓕 (φ : ℂ → ℂ) ξ) 2 volume := by
        refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) hmeas_g ?_
        filter_upwards [hdiff_ae] with ξ hξ
        rw [hξ, norm_neg]
      rw [hel, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas_g]
      have hsq_int : Integrable (fun ξ => ‖beurlingKernelMult (Rseq n) ξ * 𝓕 (φ : ℂ → ℂ) ξ‖ ^ 2)
          volume := by
        have hsqF : Integrable (fun ξ => ‖𝓕 (φ : ℂ → ℂ) ξ‖ ^ 2) volume :=
          (memLp_two_iff_integrable_sq_norm hFφ_mem.aestronglyMeasurable).mp hFφ_mem
        refine (hsqF.const_mul (4 : ℝ)).mono' (hmeas_g.norm.pow 2) ?_
        filter_upwards with ξ
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        have hb : ‖beurlingKernelMult (Rseq n) ξ‖ ^ 2 ≤ 4 := by
          have := norm_beurlingKernelMult_le (Rseq n) ξ
          nlinarith [norm_nonneg (beurlingKernelMult (Rseq n) ξ)]
        nlinarith [sq_nonneg ‖𝓕 (φ : ℂ → ℂ) ξ‖]
      have hlint : ∫⁻ ξ, ‖beurlingKernelMult (Rseq n) ξ * 𝓕 (φ : ℂ → ℂ) ξ‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (∫ ξ, ‖beurlingKernelMult (Rseq n) ξ * 𝓕 (φ : ℂ → ℂ) ξ‖ ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun _ => sq_nonneg _)]
        refine lintegral_congr fun ξ => ?_
        rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
      simp only [ENNReal.toReal_ofNat]
      rw [hlint, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _)
        (by norm_num),
        ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _),
        Real.sqrt_eq_rpow]
    simp_rw [hnorm_eq]
    have hzero : Tendsto (fun n : ℕ =>
        ∫ ξ, ‖beurlingKernelMult (Rseq n) ξ * 𝓕 (φ : ℂ → ℂ) ξ‖ ^ 2) atTop (𝓝 0) := by
      have hsqF : Integrable (fun ξ => ‖𝓕 (φ : ℂ → ℂ) ξ‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm hFφ_mem.aestronglyMeasurable).mp hFφ_mem
      rw [show (0 : ℝ) = ∫ _ : ℂ, (0 : ℝ) by simp]
      refine tendsto_integral_of_dominated_convergence (fun ξ => 4 * ‖𝓕 (φ : ℂ → ℂ) ξ‖ ^ 2)
        ?_ (hsqF.const_mul 4) ?_ ?_
      · intro n
        exact ((measurable_beurlingKernelMult (Rseq n)).aestronglyMeasurable.mul
          hFφ_mem.aestronglyMeasurable).norm.pow 2
      · intro n; refine ae_of_all _ fun ξ => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        have hb : ‖beurlingKernelMult (Rseq n) ξ‖ ^ 2 ≤ 4 := by
          have := norm_beurlingKernelMult_le (Rseq n) ξ
          nlinarith [norm_nonneg (beurlingKernelMult (Rseq n) ξ)]
        nlinarith [sq_nonneg ‖𝓕 (φ : ℂ → ℂ) ξ‖]
      · have hne : ∀ᵐ ξ : ℂ ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
        filter_upwards [hne] with ξ hξ
        have hRtop : Tendsto Rseq atTop atTop :=
          (tendsto_atTop_add_const_left atTop ε tendsto_natCast_atTop_atTop).atTop_add
            tendsto_const_nhds
        have ht := (tendsto_beurlingKernelMult_atTop hξ).comp hRtop
        have ht2 : Tendsto (fun n : ℕ => ‖beurlingKernelMult (Rseq n) ξ * 𝓕 (φ : ℂ → ℂ) ξ‖ ^ 2)
            atTop (𝓝 (‖(0 : ℂ) * 𝓕 (φ : ℂ → ℂ) ξ‖ ^ 2)) :=
          ((ht.mul_const (𝓕 (φ : ℂ → ℂ) ξ)).norm).pow 2
        simpa using ht2
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hzero
    simpa [Function.comp_def, Real.sqrt_zero] using hcomp
  have ht_meas : TendstoInMeasure volume
      (fun n : ℕ => convAnn ε (Rseq n) φ) atTop (Mlp : ℂ → ℂ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) ?_
    have hconv_eq : ∀ n : ℕ,
        eLpNorm (convAnn ε (Rseq n) φ - (Mlp : ℂ → ℂ)) 2 volume =
          ENNReal.ofReal ‖(hconv_mem n).2.toLp (convAnn ε (Rseq n) φ) - Mlp‖ := by
      intro n
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      refine eLpNorm_congr_ae ?_
      filter_upwards [(hconv_mem n).2.coeFn_toLp,
        Lp.coeFn_sub ((hconv_mem n).2.toLp (convAnn ε (Rseq n) φ)) Mlp] with z hz hsub
      simp only [Pi.sub_apply] at hsub ⊢
      rw [hsub, hz]
    simp_rw [hconv_eq]
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_iff_norm_sub_tendsto_zero.mp hconv_tendsto_L2)
  obtain ⟨ns, hns_mono, hns_ae⟩ := ht_meas.exists_seq_tendsto_ae
  have hpt : ∀ z : ℂ, Tendsto (fun n : ℕ => convAnn ε (Rseq n) φ z) atTop
      (𝓝 (beurlingTrunc ε φ z)) := by
    intro z
    rw [beurlingTrunc_eq_integral_sub]
    have hdom : Integrable (fun u : ℂ => ‖beurlingKernel ε u * φ (z - u)‖) volume := by
      have hint_orig := integrableOn_beurlingTrunc_of_memLp (p := 2) (by norm_num)
        (by simpa using φ.memLp 2 volume) hε z
      have h1 : Integrable (fun u : ℂ => beurlingKernel ε u * φ (z - u)) volume := by
        have htrans := (Measure.measurePreserving_sub_left volume z).integrable_comp_emb
          (measurableEmbedding_subLeft z)
          (g := Set.indicator {w : ℂ | ε < ‖w - z‖}
            (fun w => -(1 / (Real.pi : ℂ)) * (φ w / (z - w) ^ 2)))
        have hint' : Integrable (Set.indicator {w : ℂ | ε < ‖w - z‖}
            (fun w => -(1 / (Real.pi : ℂ)) * (φ w / (z - w) ^ 2))) volume :=
          (integrable_indicator_iff (measurableSet_gt_norm_sub z ε)).mpr
            (hint_orig.const_mul (-(1 / (Real.pi : ℂ))))
        exact (htrans.mpr hint').congr (ae_of_all _ fun u => by
          simp only [Function.comp_apply]
          by_cases hu : ε < ‖u‖
          · have hmem : z - u ∈ {w : ℂ | ε < ‖w - z‖} := by simpa using hu
            simp only [indicator_of_mem hmem, beurlingKernel, hu, ↓reduceIte, sub_sub_cancel]
            ring
          · simp [beurlingKernel, hu])
      exact h1.norm
    refine tendsto_integral_of_dominated_convergence
      (fun u => ‖beurlingKernel ε u * φ (z - u)‖) ?_ hdom ?_ ?_
    · intro n
      have hK := (beurlingKernelAnn_integrable (R := Rseq n) hε).aestronglyMeasurable
      exact hK.mul (φ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · intro n; refine ae_of_all _ fun u => ?_
      by_cases hu : ε < ‖u‖ ∧ ‖u‖ < Rseq n
      · simp [beurlingKernelAnn, beurlingKernel, hu]
      · simp only [beurlingKernelAnn, hu, ↓reduceIte, zero_mul, norm_zero]
        exact norm_nonneg _
    · refine ae_of_all _ fun u => ?_
      have hev : (fun n : ℕ => beurlingKernelAnn ε (Rseq n) u * φ (z - u)) =ᶠ[atTop]
          fun _ => beurlingKernel ε u * φ (z - u) := by
        obtain ⟨N, hN⟩ := exists_nat_gt ‖u‖
        filter_upwards [eventually_ge_atTop N] with n hn
        have huR : ‖u‖ < Rseq n := by
          dsimp [Rseq]
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        by_cases hu : ε < ‖u‖
        · simp [beurlingKernelAnn, beurlingKernel, hu, huR]
        · simp [beurlingKernelAnn, beurlingKernel, hu]
      exact tendsto_const_nhds.congr' hev.symm
  have hae_eq : beurlingTrunc ε φ =ᵐ[volume] (Mlp : ℂ → ℂ) := by
    filter_upwards [hns_ae] with z hz
    exact tendsto_nhds_unique ((hpt z).comp hns_mono.tendsto_atTop) hz
  have hmem : MemLp (beurlingTrunc ε φ) 2 volume := (Lp.memLp Mlp).ae_eq hae_eq.symm
  refine ⟨hmem, ?_⟩
  have htoLp_eq : hmem.toLp (beurlingTrunc ε φ) = Mlp := by
    apply Lp.ext
    filter_upwards [hmem.coeFn_toLp, hae_eq] with z hz1 hz2
    rw [hz1, hz2]
  rw [htoLp_eq]
  have hFM : 𝓕 Mlp = hmult_mem.toLp _ := (Lp.fourierTransformₗᵢ ℂ ℂ).apply_symm_apply _
  rw [hFM]
  exact hmult_mem.coeFn_toLp

private theorem eLpNorm_two_eq_ofReal_sqrt {f : ℂ → ℂ} (hf : MemLp f 2 volume) :
    eLpNorm f 2 volume = ENNReal.ofReal (Real.sqrt (∫ z, ‖f z‖ ^ 2)) := by
  have hsq : Integrable (fun z => ‖f z‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have hlint : ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ z, ‖f z‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun _ => sq_nonneg _)]
    refine lintegral_congr fun z => ?_
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num),
    Real.sqrt_eq_rpow]

private theorem norm_integral_mul_le_eLpNorm_two {f g : ℂ → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ‖∫ z, f z * g z‖ ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  have hint : Integrable (f * g) volume := hf.integrable_mul hg
  have hhol : eLpNorm (f * g) 1 volume ≤ eLpNorm f 2 volume * eLpNorm g 2 volume := by
    simpa [Pi.smul_apply, smul_eq_mul] using
      eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
        hf.aestronglyMeasurable hg.aestronglyMeasurable
  have h1 : ∫ z, ‖(f * g) z‖ = (eLpNorm (f * g) 1 volume).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable]
  calc ‖∫ z, f z * g z‖
      ≤ ∫ z, ‖(f * g) z‖ := norm_integral_le_integral_norm _
    _ = (eLpNorm (f * g) 1 volume).toReal := h1
    _ ≤ (eLpNorm f 2 volume * eLpNorm g 2 volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne) hhol
    _ = (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := ENNReal.toReal_mul

private theorem eLpNorm_beurlingTrunc_two_le_of_schwartz (φ : 𝓢(ℂ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (beurlingTrunc ε φ) 2 volume ≤ 2 * eLpNorm (φ : ℂ → ℂ) 2 volume := by
  obtain ⟨hmem, hF⟩ := beurlingTrunc_L2_of_schwartz φ hε
  have h1 : eLpNorm (beurlingTrunc ε φ) 2 volume =
      eLpNorm ((𝓕 (hmem.toLp (beurlingTrunc ε φ)) : Lp (α := ℂ) ℂ 2 volume) : ℂ → ℂ) 2 volume := by
    have hn : ‖hmem.toLp (beurlingTrunc ε φ)‖ = ‖𝓕 (hmem.toLp (beurlingTrunc ε φ))‖ :=
      (Lp.norm_fourier_eq _).symm
    rw [Lp.norm_def, Lp.norm_def] at hn
    have hEq := (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).mp hn
    rw [← eLpNorm_congr_ae hmem.coeFn_toLp, hEq]
  have h2 : eLpNorm (φ : ℂ → ℂ) 2 volume = eLpNorm (𝓕 (φ : ℂ → ℂ)) 2 volume := by
    have hn : ‖φ.toLp 2 volume‖ = ‖𝓕 (φ.toLp 2 volume)‖ := (Lp.norm_fourier_eq _).symm
    rw [SchwartzMap.toLp_fourier_eq, Lp.norm_def, Lp.norm_def] at hn
    have hEq := (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).mp hn
    have hc1 : (φ.toLp 2 volume : ℂ → ℂ) =ᵐ[volume] φ := SchwartzMap.coeFn_toLp φ 2 volume
    have hc2 : ((𝓕 φ).toLp 2 volume : ℂ → ℂ) =ᵐ[volume] 𝓕 (φ : ℂ → ℂ) :=
      SchwartzMap.coeFn_toLp (𝓕 φ) 2 volume
    rw [← eLpNorm_congr_ae hc1, hEq, eLpNorm_congr_ae hc2]
  rw [h1, h2, eLpNorm_congr_ae hF]
  have hle : eLpNorm (fun ξ => beurlingKernelMult ε ξ * 𝓕 (φ : ℂ → ℂ) ξ) 2 volume ≤
      eLpNorm ((2 : ℂ) • 𝓕 (φ : ℂ → ℂ)) 2 volume := by
    have hFφ_mem : MemLp (𝓕 (φ : ℂ → ℂ)) 2 volume := by
      simpa [SchwartzMap.fourier_coe] using (𝓕 φ).memLp 2 volume
    refine eLpNorm_mono_ae
      ((measurable_beurlingKernelMult ε).aestronglyMeasurable.mul hFφ_mem.aestronglyMeasurable) ?_
    filter_upwards with ξ
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_right (norm_beurlingKernelMult_le ε ξ) (norm_nonneg _)
  refine hle.trans ?_
  rw [eLpNorm_const_smul]
  simp [eNorm_eq_nnNorm]

private theorem eLpNorm_beurlingTrunc_sub_beurlingL2_eq_of_schwartz (φ : 𝓢(ℂ, ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (fun z => beurlingTrunc ε φ z - (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z) 2 volume =
      ENNReal.ofReal (Real.sqrt
        (∫ ξ, ‖(beurlingKernelMult ε ξ - beurlingMult ξ) * 𝓕 (φ : ℂ → ℂ) ξ‖ ^ 2)) := by
  have hFφ_mem : MemLp (𝓕 (φ : ℂ → ℂ)) 2 volume := by
    simpa [SchwartzMap.fourier_coe] using (𝓕 φ).memLp 2 volume
  obtain ⟨hmem, hF⟩ := beurlingTrunc_L2_of_schwartz φ hε
  let dLp : Lp (α := ℂ) ℂ 2 volume := hmem.toLp (beurlingTrunc ε φ) - beurlingL2 (φ.toLp 2 volume)
  have h1 : eLpNorm (fun z => beurlingTrunc ε φ z - (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z)
      2 volume = eLpNorm (dLp : ℂ → ℂ) 2 volume := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp,
      Lp.coeFn_sub (hmem.toLp (beurlingTrunc ε φ)) (beurlingL2 (φ.toLp 2 volume))] with z hz hsub
    simp only [dLp, Pi.sub_apply] at hsub ⊢
    rw [hsub, hz]
  have h2 : eLpNorm (dLp : ℂ → ℂ) 2 volume =
      eLpNorm ((𝓕 dLp : Lp (α := ℂ) ℂ 2 volume) : ℂ → ℂ) 2 volume := by
    have hn : ‖dLp‖ = ‖𝓕 dLp‖ := (Lp.norm_fourier_eq dLp).symm
    rw [Lp.norm_def, Lp.norm_def] at hn
    exact (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).mp hn
  have hFd : 𝓕 dLp = 𝓕 (hmem.toLp (beurlingTrunc ε φ)) - 𝓕 (beurlingL2 (φ.toLp 2 volume)) :=
    (Lp.fourierTransformₗᵢ ℂ ℂ).map_sub _ _
  have hdiff_ae : ((𝓕 dLp : Lp (α := ℂ) ℂ 2 volume) : ℂ → ℂ) =ᵐ[volume]
      fun ξ => (beurlingKernelMult ε ξ - beurlingMult ξ) * 𝓕 (φ : ℂ → ℂ) ξ := by
    have hFφ_coe : ((𝓕 (φ.toLp 2 volume) : Lp (α := ℂ) ℂ 2 volume) : ℂ → ℂ) =ᵐ[volume]
        𝓕 (φ : ℂ → ℂ) := by
      rw [SchwartzMap.toLp_fourier_eq]
      exact SchwartzMap.coeFn_toLp (𝓕 φ) 2 volume
    rw [hFd]
    filter_upwards [Lp.coeFn_sub (𝓕 (hmem.toLp (beurlingTrunc ε φ)))
        (𝓕 (beurlingL2 (φ.toLp 2 volume))), hF, fourier_beurlingL2_coeFn (φ.toLp 2 volume),
        hFφ_coe] with ξ hsub h1' h2' h3'
    simp only [Pi.sub_apply] at hsub ⊢
    rw [hsub, h1', h2', h3']
    ring
  have hmem_rhs : MemLp (fun ξ => (beurlingKernelMult ε ξ - beurlingMult ξ) * 𝓕 (φ : ℂ → ℂ) ξ)
      2 volume := (Lp.memLp (𝓕 dLp)).ae_eq hdiff_ae
  rw [h1, h2, eLpNorm_congr_ae hdiff_ae, eLpNorm_two_eq_ofReal_sqrt hmem_rhs]

private theorem tendsto_eLpNorm_beurlingTrunc_sub_beurlingL2_of_schwartz (φ : 𝓢(ℂ, ℂ)) :
    Tendsto (fun ε : ℝ =>
      eLpNorm (fun z => beurlingTrunc ε φ z - (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z) 2 volume)
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  have hFφ_mem : MemLp (𝓕 (φ : ℂ → ℂ)) 2 volume := by
    simpa [SchwartzMap.fourier_coe] using (𝓕 φ).memLp 2 volume
  have hsqF : Integrable (fun ξ => ‖𝓕 (φ : ℂ → ℂ) ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hFφ_mem.aestronglyMeasurable).mp hFφ_mem
  have hev : (fun ε : ℝ =>
      eLpNorm (fun z => beurlingTrunc ε φ z - (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z) 2 volume)
      =ᶠ[𝓝[Set.Ioi 0] 0]
      fun ε => ENNReal.ofReal (Real.sqrt
        (∫ ξ, ‖(beurlingKernelMult ε ξ - beurlingMult ξ) * 𝓕 (φ : ℂ → ℂ) ξ‖ ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact eLpNorm_beurlingTrunc_sub_beurlingL2_eq_of_schwartz φ hε
  refine Tendsto.congr' hev.symm ?_
  rw [← ENNReal.ofReal_zero, ← Real.sqrt_zero]
  refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (Real.continuous_sqrt.tendsto 0)).comp ?_
  rw [show (0 : ℝ) = ∫ _ : ℂ, (0 : ℝ) by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => 9 * ‖𝓕 (φ : ℂ → ℂ) ξ‖ ^ 2)
    ?_ ?_ (hsqF.const_mul 9) ?_
  · refine Eventually.of_forall fun ε => ?_
    exact (((measurable_beurlingKernelMult ε).sub measurable_beurlingMult).aestronglyMeasurable.mul
      hFφ_mem.aestronglyMeasurable).norm.pow 2
  · refine Eventually.of_forall fun ε => ae_of_all _ fun ξ => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    have hb : ‖beurlingKernelMult ε ξ - beurlingMult ξ‖ ^ 2 ≤ 9 := by
      have h3 : ‖beurlingKernelMult ε ξ - beurlingMult ξ‖ ≤ 3 :=
        (norm_sub_le _ _).trans
          (by linarith [norm_beurlingKernelMult_le ε ξ, norm_beurlingMult_le_one ξ])
      nlinarith [norm_nonneg (beurlingKernelMult ε ξ - beurlingMult ξ)]
    nlinarith [sq_nonneg ‖𝓕 (φ : ℂ → ℂ) ξ‖]
  · refine ae_of_all _ fun ξ => ?_
    have ht := tendsto_beurlingKernelMult_zero ξ
    have ht2 : Tendsto (fun ε : ℝ =>
        ‖(beurlingKernelMult ε ξ - beurlingMult ξ) * 𝓕 (φ : ℂ → ℂ) ξ‖ ^ 2)
        (𝓝[Set.Ioi 0] 0) (𝓝 (‖(beurlingMult ξ - beurlingMult ξ) * 𝓕 (φ : ℂ → ℂ) ξ‖ ^ 2)) :=
      (((ht.sub tendsto_const_nhds).mul_const (𝓕 (φ : ℂ → ℂ) ξ)).norm).pow 2
    simpa using ht2

private theorem norm_beurlingTrunc_sub_le_of_memLp_two {f g : ℂ → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖beurlingTrunc ε f z - beurlingTrunc ε g z‖ ≤
      (Real.sqrt Real.pi * ε)⁻¹ * (eLpNorm (fun w => f w - g w) 2 volume).toReal := by
  have hint_f := integrableOn_beurlingTrunc_of_memLp (p := 2) (by norm_num) (by simpa using hf) hε z
  have hint_g := integrableOn_beurlingTrunc_of_memLp (p := 2) (by norm_num) (by simpa using hg) hε z
  have hsub : beurlingTrunc ε f z - beurlingTrunc ε g z =
      beurlingTrunc ε (fun w => f w - g w) z := by
    simp only [beurlingTrunc]
    rw [← mul_sub, ← integral_sub hint_f hint_g]
    congr 1
    refine setIntegral_congr_fun (measurableSet_gt_norm_sub z ε) fun w _ => ?_
    ring
  rw [hsub, beurlingTrunc, norm_mul, norm_neg, one_div, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hK2 : eLpNorm (Set.indicator {w : ℂ | ε < ‖w - z‖} (fun w : ℂ => ((z - w) ^ 2)⁻¹))
      2 volume = ENNReal.ofReal (Real.sqrt Real.pi / ε) := by
    have hm : AEStronglyMeasurable
        (Set.indicator {w : ℂ | ε < ‖w - z‖} (fun w : ℂ => ((z - w) ^ 2)⁻¹)) volume :=
      ((show Measurable (fun w : ℂ => ((z - w) ^ 2)⁻¹) by fun_prop).indicator
        (measurableSet_gt_norm_sub z ε)).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm]
    simp only [ENNReal.toReal_ofNat]
    have htrans : ∫⁻ w : ℂ, ‖Set.indicator {w : ℂ | ε < ‖w - z‖}
        (fun w : ℂ => ((z - w) ^ 2)⁻¹) w‖ₑ ^ (2 : ℝ) =
        ∫⁻ u in {u : ℂ | ε < ‖u‖}, ENNReal.ofReal (‖u‖ ^ (-4 : ℝ)) := by
      rw [← (Measure.measurePreserving_sub_left volume z).lintegral_comp_emb
        (measurableEmbedding_subLeft z), ← lintegral_indicator (measurableSet_gt_norm ε)]
      congr 1; ext u
      by_cases hu : ε < ‖u‖
      · have hmem : z - u ∈ {w : ℂ | ε < ‖w - z‖} := by simpa using hu
        have hum : u ∈ {u : ℂ | ε < ‖u‖} := hu
        rw [indicator_of_mem hmem, indicator_of_mem hum, sub_sub_cancel]
        have hu0 : 0 < ‖u‖ := hε.trans hu
        rw [eNorm_inv (pow_ne_zero 2 (norm_pos_iff.mp hu0)), eNorm_pow, eNorm_eq_nnNorm,
          ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ← ENNReal.ofReal_pow (norm_nonneg u),
          ← ENNReal.ofReal_inv_of_pos (pow_pos hu0 2),
          ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (pow_pos hu0 2))]
        congr 1
        rw [Real.rpow_two, inv_pow, ← pow_mul, show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg (norm_nonneg u), Real.rpow_natCast]
      · have hnmem : z - u ∉ {w : ℂ | ε < ‖w - z‖} := by simpa using hu
        have hnum : u ∉ {u : ℂ | ε < ‖u‖} := hu
        rw [indicator_of_notMem hnmem, indicator_of_notMem hnum, eNorm_zero,
          ENNReal.zero_rpow_of_pos (by norm_num)]
    have hval : -2 * Real.pi * ε ^ ((-4 : ℝ) + 2) / ((-4 : ℝ) + 2) = Real.pi / ε ^ 2 := by
      rw [show (-4 : ℝ) + 2 = -2 by norm_num, Real.rpow_neg hε.le, Real.rpow_two]
      field_simp [hε.ne']
    rw [htrans, lintegral_norm_rpow_Ioi (by norm_num) hε, hval,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hε.le]
  have hint_norm : ‖∫ w in {w : ℂ | ε < ‖w - z‖}, (f w - g w) / (z - w) ^ 2‖ ≤
      (Real.sqrt Real.pi / ε) * (eLpNorm (fun w => f w - g w) 2 volume).toReal := by
    have hmem_K : MemLp (Set.indicator {w : ℂ | ε < ‖w - z‖}
        (fun w : ℂ => ((z - w) ^ 2)⁻¹)) 2 volume := by
      change eLpNorm _ 2 volume < ∞
      rw [hK2]; exact ENNReal.ofReal_lt_top
    have hrew : ∫ w in {w : ℂ | ε < ‖w - z‖}, (f w - g w) / (z - w) ^ 2 =
        ∫ w, (f w - g w) * Set.indicator {w : ℂ | ε < ‖w - z‖} (fun w => ((z - w) ^ 2)⁻¹) w := by
      rw [← integral_indicator (measurableSet_gt_norm_sub z ε)]
      congr 1; ext w
      by_cases hw : ε < ‖w - z‖
      · have hwm : w ∈ {w : ℂ | ε < ‖w - z‖} := hw
        simp [indicator_of_mem hwm, div_eq_mul_inv]
      · have hwnm : w ∉ {w : ℂ | ε < ‖w - z‖} := hw
        simp [indicator_of_notMem hwnm]
    rw [hrew]
    have hcs := norm_integral_mul_le_eLpNorm_two (hf.sub hg) hmem_K
    rwa [hK2, ENNReal.toReal_ofReal (by positivity), mul_comm] at hcs
  calc Real.pi⁻¹ * ‖∫ w in {w : ℂ | ε < ‖w - z‖}, (f w - g w) / (z - w) ^ 2‖
      ≤ Real.pi⁻¹ * ((Real.sqrt Real.pi / ε) * (eLpNorm (fun w => f w - g w) 2 volume).toReal) :=
        mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = (Real.sqrt Real.pi * ε)⁻¹ * (eLpNorm (fun w => f w - g w) 2 volume).toReal := by
        field_simp [Real.pi_ne_zero, Real.sqrt_ne_zero'.mpr Real.pi_pos, hε.ne']
        rw [Real.sq_sqrt Real.pi_pos.le]

private theorem exists_schwartz_tendsto_Lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp (α := ℂ) ℂ p volume) :
    ∃ φ : ℕ → 𝓢(ℂ, ℂ), Tendsto (fun n => (φ n).toLp p volume) atTop (𝓝 f) := by
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := ℂ) ℂ p volume) :=
    SchwartzMap.denseRange_toLpCLM hp
  have hmem : f ∈ closure (Set.range (SchwartzMap.toLpCLM ℂ (E := ℂ) ℂ p volume)) := hdense f
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hmem
  choose φ hφ using fun n => hu_mem n
  have heq : (fun n => (φ n).toLp p volume) = u := funext hφ
  exact ⟨φ, by rwa [heq]⟩

private theorem eLpNorm_beurlingTrunc_two_le {f : ℂ → ℂ} (hf : MemLp f 2 volume)
    {ε : ℝ} (hε : 0 < ε) :
    MemLp (beurlingTrunc ε f) 2 volume ∧
      eLpNorm (beurlingTrunc ε f) 2 volume ≤ 2 * eLpNorm f 2 volume := by
  obtain ⟨φ, hφ_lim⟩ := exists_schwartz_tendsto_Lp (p := 2) (by norm_num) (hf.toLp f)
  have hφ_eLp : Tendsto (fun n => eLpNorm (fun w => f w - φ n w) 2 volume) atTop (𝓝 0) := by
    have heq : ∀ n : ℕ, eLpNorm (fun w => f w - φ n w) 2 volume =
        ENNReal.ofReal ‖hf.toLp f - (φ n).toLp 2 volume‖ := by
      intro n
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      refine eLpNorm_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, SchwartzMap.coeFn_toLp (φ n) 2 volume,
        Lp.coeFn_sub (hf.toLp f) ((φ n).toLp 2 volume)] with w hw1 hw2 hsub
      simp only [Pi.sub_apply] at hsub ⊢
      rw [hsub, hw1, hw2]
    simp_rw [heq]
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim)
  have hpt : ∀ z : ℂ, Tendsto (fun n => beurlingTrunc ε (φ n) z) atTop
      (𝓝 (beurlingTrunc ε f z)) := by
    intro z
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero
      (g := fun n => (Real.sqrt Real.pi * ε)⁻¹ * (eLpNorm (fun w => f w - φ n w) 2 volume).toReal)
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · rw [norm_sub_rev]
      exact norm_beurlingTrunc_sub_le_of_memLp_two hf ((φ n).memLp 2 volume) hε z
    · have htoReal : Tendsto (fun n => (eLpNorm (fun w => f w - φ n w) 2 volume).toReal)
          atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (ENNReal.tendsto_toReal (by norm_num : (0 : ℝ≥0∞) ≠ ∞)).comp hφ_eLp
      simpa using htoReal.const_mul (Real.sqrt Real.pi * ε)⁻¹
  have hmeas_φ : ∀ n : ℕ, AEStronglyMeasurable (beurlingTrunc ε (φ n)) volume := fun n =>
    (beurlingTrunc_L2_of_schwartz (φ n) hε).choose.aestronglyMeasurable
  have hmeas_f : AEStronglyMeasurable (beurlingTrunc ε f) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas_φ (ae_of_all _ hpt)
  have hle : eLpNorm (beurlingTrunc ε f) 2 volume ≤ 2 * eLpNorm f 2 volume := by
    have hfatou : eLpNorm (beurlingTrunc ε f) 2 volume ≤
        liminf (fun n => eLpNorm (beurlingTrunc ε (φ n)) 2 volume) atTop :=
      Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas_φ (beurlingTrunc ε f) hmeas_f (ae_of_all _ hpt)
    have hlim_rhs : Tendsto (fun n => (2 : ℝ≥0∞) * eLpNorm (φ n : ℂ → ℂ) 2 volume)
        atTop (𝓝 (2 * eLpNorm f 2 volume)) := by
      have hnorm : Tendsto (fun n => eLpNorm (φ n : ℂ → ℂ) 2 volume) atTop
          (𝓝 (eLpNorm f 2 volume)) := by
        have h1 : ∀ n, eLpNorm (φ n : ℂ → ℂ) 2 volume =
            ENNReal.ofReal ‖(φ n).toLp 2 volume‖ := fun n => by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
            eLpNorm_congr_ae (SchwartzMap.coeFn_toLp (φ n) 2 volume)]
        have h2 : eLpNorm f 2 volume = ENNReal.ofReal ‖hf.toLp f‖ := by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
            eLpNorm_congr_ae hf.coeFn_toLp]
        simp_rw [h1, h2]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hφ_lim.norm
      exact ENNReal.Tendsto.const_mul hnorm (Or.inr (by norm_num))
    refine hfatou.trans ?_
    refine le_trans (liminf_le_liminf (Eventually.of_forall fun n =>
      eLpNorm_beurlingTrunc_two_le_of_schwartz (φ n) hε)) ?_
    exact hlim_rhs.liminf_eq.le
  exact ⟨lt_of_le_of_lt hle (ENNReal.mul_lt_top (by norm_num) hf.eLpNorm_lt_top), hle⟩

private theorem eLpNorm_beurlingL2_sub_eq {f g : ℂ → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    eLpNorm (fun z => (beurlingL2 (hg.toLp g) : ℂ → ℂ) z - (beurlingL2 (hf.toLp f) : ℂ → ℂ) z)
      2 volume = eLpNorm (f - g) 2 volume := by
  have hnorm : ‖beurlingL2 (hg.toLp g) - beurlingL2 (hf.toLp f)‖ =
      ‖hf.toLp f - hg.toLp g‖ := by
    rw [← map_sub, beurlingL2.norm_map, norm_sub_rev]
  rw [Lp.norm_def, Lp.norm_def] at hnorm
  have hEq := (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).mp hnorm
  have hc1 : ((beurlingL2 (hg.toLp g) - beurlingL2 (hf.toLp f) :
      Lp (α := ℂ) ℂ 2 volume) : ℂ → ℂ) =ᵐ[volume]
      fun z => (beurlingL2 (hg.toLp g) : ℂ → ℂ) z - (beurlingL2 (hf.toLp f) : ℂ → ℂ) z :=
    Lp.coeFn_sub _ _
  have hc2 : ((hf.toLp f - hg.toLp g : Lp (α := ℂ) ℂ 2 volume) : ℂ → ℂ) =ᵐ[volume] f - g := by
    filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g),
      hf.coeFn_toLp, hg.coeFn_toLp] with w hsub h1 h2
    simp only [Pi.sub_apply] at hsub ⊢
    rw [hsub, h1, h2]
  rw [← eLpNorm_congr_ae hc1, hEq, eLpNorm_congr_ae hc2]

private theorem eLpNorm_beurlingTrunc_sub_beurlingL2_le {f : ℂ → ℂ} (hf : MemLp f 2 volume)
    (φ : 𝓢(ℂ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (fun z => beurlingTrunc ε f z - (beurlingL2 (hf.toLp f) : ℂ → ℂ) z) 2 volume ≤
      3 * eLpNorm (f - ⇑φ) 2 volume +
      eLpNorm (fun z => beurlingTrunc ε φ z - (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z)
        2 volume := by
  have hsub_trunc : ∀ z : ℂ, beurlingTrunc ε f z - beurlingTrunc ε φ z =
      beurlingTrunc ε (f - ⇑φ) z := by
    intro z
    have h1 := integrableOn_beurlingTrunc_of_memLp (p := 2) (by norm_num) (by simpa using hf) hε z
    have h2 := integrableOn_beurlingTrunc_of_memLp (p := 2) (by norm_num)
      (by simpa using φ.memLp 2 volume) hε z
    simp only [beurlingTrunc]
    rw [← mul_sub, ← integral_sub h1 h2]
    congr 1; refine setIntegral_congr_fun (measurableSet_gt_norm_sub z ε) fun w _ => by
      simp only [Pi.sub_apply]; ring
  have hφ_toLp : φ.toLp 2 volume = (φ.memLp 2 volume).toLp φ := by
    apply Lp.ext
    exact (SchwartzMap.coeFn_toLp φ 2 volume).trans (φ.memLp 2 volume).coeFn_toLp.symm
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have htri : ∀ a b c : ℂ → ℂ,
      eLpNorm ((a + b) + c) 2 volume ≤
        eLpNorm a 2 volume + eLpNorm b 2 volume + eLpNorm c 2 volume := fun a b c =>
    (eLpNorm_add_le (f := a + b) (g := c) h12).trans
      (add_le_add (eLpNorm_add_le (f := a) (g := b) h12) le_rfl)
  have hrew : (fun z => beurlingTrunc ε f z - (beurlingL2 (hf.toLp f) : ℂ → ℂ) z) =
      (beurlingTrunc ε (f - ⇑φ) +
        fun z => beurlingTrunc ε φ z - (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z) +
      fun z => (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z - (beurlingL2 (hf.toLp f) : ℂ → ℂ) z := by
    ext z; simp only [Pi.add_apply]; rw [← hsub_trunc z]; ring
  have hterm1 : eLpNorm (beurlingTrunc ε (f - ⇑φ)) 2 volume ≤ 2 * eLpNorm (f - ⇑φ) 2 volume :=
    (eLpNorm_beurlingTrunc_two_le (hf.sub (φ.memLp 2 volume)) hε).2
  have hterm3 : eLpNorm (fun z => (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z -
      (beurlingL2 (hf.toLp f) : ℂ → ℂ) z) 2 volume = eLpNorm (f - ⇑φ) 2 volume := by
    rw [hφ_toLp]
    exact eLpNorm_beurlingL2_sub_eq hf (φ.memLp 2 volume)
  have hsum3 : (2 : ℝ≥0∞) * eLpNorm (f - ⇑φ) 2 volume + eLpNorm (f - ⇑φ) 2 volume =
      3 * eLpNorm (f - ⇑φ) 2 volume := by
    rw [show (3 : ℝ≥0∞) = 2 + 1 by norm_num, add_mul, one_mul]
  rw [hrew]
  refine (htri _ _ _).trans ?_
  rw [hterm3, add_right_comm]
  refine add_le_add ?_ le_rfl
  rw [← hsum3]
  exact add_le_add hterm1 le_rfl

private theorem tendsto_eLpNorm_beurlingTrunc_sub_beurlingL2 {f : ℂ → ℂ} (hf : MemLp f 2 volume) :
    Tendsto (fun ε : ℝ =>
      eLpNorm (fun z => beurlingTrunc ε f z - (beurlingL2 (hf.toLp f) : ℂ → ℂ) z) 2 volume)
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  obtain ⟨φ, hφ_lim⟩ := exists_schwartz_tendsto_Lp (p := 2) (by norm_num) (hf.toLp f)
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hφ_eLp : Tendsto (fun n => eLpNorm (f - ⇑(φ n)) 2 volume) atTop (𝓝 0) := by
    have heq : ∀ n : ℕ, eLpNorm (f - ⇑(φ n)) 2 volume =
        ENNReal.ofReal ‖hf.toLp f - (φ n).toLp 2 volume‖ := by
      intro n
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      refine eLpNorm_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, SchwartzMap.coeFn_toLp (φ n) 2 volume,
        Lp.coeFn_sub (hf.toLp f) ((φ n).toLp 2 volume)] with w hw1 hw2 hsub
      simp only [Pi.sub_apply] at hsub ⊢
      rw [hsub, hw1, hw2]
    simp_rw [heq]
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim)
  have hmul3 : Tendsto (fun n => (3 : ℝ≥0∞) * eLpNorm (f - ⇑(φ n)) 2 volume)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hφ_eLp (Or.inr (by norm_num : (3 : ℝ≥0∞) ≠ ∞))
  have hη2 : 0 < η / 2 := ENNReal.div_pos hη.ne' (by norm_num)
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_nhds_zero.mp hmul3 (η / 2) hη2).exists
  have hsch := ENNReal.tendsto_nhds_zero.mp
    (tendsto_eLpNorm_beurlingTrunc_sub_beurlingL2_of_schwartz (φ N)) (η / 2) hη2
  filter_upwards [self_mem_nhdsWithin, hsch] with ε hε hε_sch
  exact (eLpNorm_beurlingTrunc_sub_beurlingL2_le hf (φ N) hε).trans
    ((add_le_add hN hε_sch).trans (ENNReal.add_halves η).le)

private theorem beurlingL2_ae_eq_beurlingTrunc_on_disjoint {f : ℂ → ℂ} (hf : MemLp f 2 volume)
    {s : Set ℂ} (hs : MeasurableSet s) {δ : ℝ} (hδ : 0 < δ)
    (hvanish : ∀ x ∈ s, ∀ w : ℂ, ‖w - x‖ ≤ δ → f w = 0) :
    ∀ᵐ x ∂(volume.restrict s), (beurlingL2 (hf.toLp f) : ℂ → ℂ) x = beurlingTrunc δ f x := by
  have hconst : ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ x ∈ s, beurlingTrunc ε f x = beurlingTrunc δ f x := by
    intro ε hε hεδ x hx
    simp only [beurlingTrunc]
    congr 1
    rw [← integral_indicator (measurableSet_gt_norm_sub x ε),
      ← integral_indicator (measurableSet_gt_norm_sub x δ)]
    congr 1; ext w
    by_cases h1 : δ < ‖w - x‖
    · have h2 : ε < ‖w - x‖ := lt_of_le_of_lt hεδ h1
      have hm1 : w ∈ {w : ℂ | δ < ‖w - x‖} := h1
      have hm2 : w ∈ {w : ℂ | ε < ‖w - x‖} := h2
      rw [indicator_of_mem hm1, indicator_of_mem hm2]
    · have hle : ‖w - x‖ ≤ δ := not_lt.mp h1
      have hfw : f w = 0 := hvanish x hx w hle
      have hnm1 : w ∉ {w : ℂ | δ < ‖w - x‖} := h1
      rw [indicator_of_notMem hnm1]
      by_cases h2 : ε < ‖w - x‖
      · have hm2 : w ∈ {w : ℂ | ε < ‖w - x‖} := h2
        rw [indicator_of_mem hm2, hfw, zero_div]
      · have hnm2 : w ∉ {w : ℂ | ε < ‖w - x‖} := h2
        rw [indicator_of_notMem hnm2]
  have hseq_tendsto : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 1)) atTop (𝓝[Set.Ioi 0] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · exact Eventually.of_forall fun n => div_pos hδ (by positivity)
  have ht := (tendsto_eLpNorm_beurlingTrunc_sub_beurlingL2 hf).comp hseq_tendsto
  have htm : TendstoInMeasure volume
      (fun n : ℕ => beurlingTrunc (δ / ((n : ℝ) + 1)) f) atTop (beurlingL2 (hf.toLp f) : ℂ → ℂ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) ht
  obtain ⟨ns, _, hns_ae⟩ := htm.exists_seq_tendsto_ae
  filter_upwards [ae_restrict_of_ae hns_ae, ae_restrict_mem hs] with x hx hxs
  have hceq : (fun k : ℕ => beurlingTrunc (δ / ((ns k : ℝ) + 1)) f x) =
      fun _ => beurlingTrunc δ f x := by
    ext k
    refine hconst _ (div_pos hδ (by positivity)) ?_ x hxs
    exact div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) (ns k)])
  rw [hceq] at hx
  exact (tendsto_nhds_unique hx tendsto_const_nhds)

private theorem integral_beurlingTrunc_mul_eq_schwartz (φ ψ : 𝓢(ℂ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∫ z, beurlingTrunc ε φ z * ψ z = ∫ z, φ z * beurlingTrunc ε ψ z := by
  have hprod : Integrable (fun p : ℂ × ℂ =>
      Set.indicator {q : ℂ × ℂ | ε < ‖q.2 - q.1‖}
        (fun q => -(1 / (Real.pi : ℂ)) * (φ q.2 * ψ q.1 / (q.1 - q.2) ^ 2)) p)
      (volume.prod volume) := by
    have hbase : Integrable (fun p : ℂ × ℂ =>
        (Real.pi * ε ^ 2)⁻¹ * (‖φ p.2‖ * ‖ψ p.1‖)) (volume.prod volume) :=
      ((ψ.integrable.norm.mul_prod φ.integrable.norm).congr
        (ae_of_all _ fun p => mul_comm _ _)).const_mul _
    refine hbase.mono' ?_ ?_
    · have hs : MeasurableSet {q : ℂ × ℂ | ε < ‖q.2 - q.1‖} :=
        measurableSet_lt measurable_const (by fun_prop)
      have hinv : Measurable (fun q : ℂ × ℂ => ((q.1 - q.2) ^ 2)⁻¹) := by fun_prop
      have hm : AEStronglyMeasurable
          (fun q : ℂ × ℂ => -(1 / (Real.pi : ℂ)) * (φ q.2 * ψ q.1 * ((q.1 - q.2) ^ 2)⁻¹))
          (volume.prod volume) :=
        measurable_const.aestronglyMeasurable.mul
          (((φ.continuous.comp continuous_snd).mul
            (ψ.continuous.comp continuous_fst)).aestronglyMeasurable.mul
            hinv.aestronglyMeasurable)
      have hrew : (fun q : ℂ × ℂ => -(1 / (Real.pi : ℂ)) * (φ q.2 * ψ q.1 / (q.1 - q.2) ^ 2)) =
          fun q => -(1 / (Real.pi : ℂ)) * (φ q.2 * ψ q.1 * ((q.1 - q.2) ^ 2)⁻¹) := by
        ext q; simp_rw [div_eq_mul_inv]
      rw [hrew]
      exact hm.indicator hs
    · filter_upwards with ⟨z, w⟩
      by_cases h : ε < ‖w - z‖
      · have hm : (z, w) ∈ {q : ℂ × ℂ | ε < ‖q.2 - q.1‖} := h
        rw [indicator_of_mem hm, norm_mul, norm_neg, one_div, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, norm_div, norm_mul, norm_pow, norm_sub_rev z w,
          div_eq_mul_inv, mul_inv]
        dsimp only
        calc Real.pi⁻¹ * (‖φ w‖ * ‖ψ z‖ * (‖w - z‖ ^ 2)⁻¹)
            = (Real.pi⁻¹ * (‖w - z‖ ^ 2)⁻¹) * (‖φ w‖ * ‖ψ z‖) := by ring
          _ ≤ (Real.pi⁻¹ * (ε ^ 2)⁻¹) * (‖φ w‖ * ‖ψ z‖) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (inv_anti₀ (sq_pos_of_pos hε) (pow_le_pow_left₀ hε.le h.le 2)) (by positivity))
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      · have hnm : (z, w) ∉ {q : ℂ × ℂ | ε < ‖q.2 - q.1‖} := h
        rw [indicator_of_notMem hnm, norm_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hlhs : ∫ z, beurlingTrunc ε φ z * ψ z =
      ∫ z, ∫ w, Set.indicator {q : ℂ × ℂ | ε < ‖q.2 - q.1‖}
        (fun q => -(1 / (Real.pi : ℂ)) * (φ q.2 * ψ q.1 / (q.1 - q.2) ^ 2)) (z, w) := by
    congr 1; ext z
    rw [beurlingTrunc, ← integral_indicator (measurableSet_gt_norm_sub z ε),
      mul_right_comm, ← integral_const_mul]
    congr 1; ext w
    by_cases h : ε < ‖w - z‖
    · have hm1 : w ∈ {w : ℂ | ε < ‖w - z‖} := h
      have hm2 : (z, w) ∈ {q : ℂ × ℂ | ε < ‖q.2 - q.1‖} := h
      rw [indicator_of_mem hm1, indicator_of_mem hm2]; ring
    · have hnm1 : w ∉ {w : ℂ | ε < ‖w - z‖} := h
      have hnm2 : (z, w) ∉ {q : ℂ × ℂ | ε < ‖q.2 - q.1‖} := h
      rw [indicator_of_notMem hnm1, indicator_of_notMem hnm2]; ring
  have hrhs : ∫ w, φ w * beurlingTrunc ε ψ w =
      ∫ w, ∫ z, Set.indicator {q : ℂ × ℂ | ε < ‖q.2 - q.1‖}
        (fun q => -(1 / (Real.pi : ℂ)) * (φ q.2 * ψ q.1 / (q.1 - q.2) ^ 2)) (z, w) := by
    congr 1; ext w
    rw [beurlingTrunc, ← integral_indicator (measurableSet_gt_norm_sub w ε),
      ← mul_assoc, ← integral_const_mul]
    congr 1; ext z
    have hnorm : ‖z - w‖ = ‖w - z‖ := norm_sub_rev z w
    by_cases h : ε < ‖w - z‖
    · have hm1 : z ∈ {z : ℂ | ε < ‖z - w‖} := show ε < ‖z - w‖ by rwa [hnorm]
      have hm2 : (z, w) ∈ {q : ℂ × ℂ | ε < ‖q.2 - q.1‖} := h
      rw [indicator_of_mem hm1, indicator_of_mem hm2, show (w - z) ^ 2 = (z - w) ^ 2 by ring]
      ring
    · have hnm1 : z ∉ {z : ℂ | ε < ‖z - w‖} := show ¬ε < ‖z - w‖ by rwa [hnorm]
      have hnm2 : (z, w) ∉ {q : ℂ × ℂ | ε < ‖q.2 - q.1‖} := h
      rw [indicator_of_notMem hnm1, indicator_of_notMem hnm2]; ring
  rw [hlhs, hrhs]
  exact integral_integral_swap hprod

private theorem tendsto_integral_beurlingTrunc_mul_schwartz (φ ψ : 𝓢(ℂ, ℂ)) :
    Tendsto (fun ε : ℝ => ∫ z, beurlingTrunc ε φ z * ψ z) (𝓝[Set.Ioi 0] 0)
      (𝓝 (∫ z, (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z * ψ z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hψ2 : MemLp (ψ : ℂ → ℂ) 2 volume := ψ.memLp 2 volume
  refine squeeze_zero'
    (g := fun ε => (eLpNorm (fun z => beurlingTrunc ε φ z -
      (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z) 2 volume).toReal *
      (eLpNorm (ψ : ℂ → ℂ) 2 volume).toReal)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have h1 := (eLpNorm_beurlingTrunc_two_le (φ.memLp 2 volume) hε).1
    have hsub : (∫ z, beurlingTrunc ε φ z * ψ z) -
        (∫ z, (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z * ψ z) =
        ∫ z, (beurlingTrunc ε φ z - (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z) * ψ z := by
      have hi1 : Integrable (fun z => beurlingTrunc ε φ z * ψ z) volume := h1.integrable_mul hψ2
      have hi2 : Integrable (fun z => (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z * ψ z) volume :=
        (Lp.memLp (beurlingL2 (φ.toLp 2 volume))).integrable_mul hψ2
      rw [← integral_sub hi1 hi2]
      congr 1; ext z; ring
    rw [hsub]
    exact norm_integral_mul_le_eLpNorm_two
      (h1.sub (Lp.memLp (beurlingL2 (φ.toLp 2 volume)))) hψ2
  · have ht0 := (ENNReal.tendsto_toReal (by norm_num : (0 : ℝ≥0∞) ≠ ∞)).comp
      (tendsto_eLpNorm_beurlingTrunc_sub_beurlingL2_of_schwartz φ)
    simpa using ht0.mul_const (eLpNorm (ψ : ℂ → ℂ) 2 volume).toReal

private theorem integral_beurlingL2_mul_eq (f g : Lp (α := ℂ) ℂ 2 volume) :
    ∫ z, (beurlingL2 f : ℂ → ℂ) z * (g : ℂ → ℂ) z =
      ∫ z, (f : ℂ → ℂ) z * (beurlingL2 g : ℂ → ℂ) z := by
  have hsch : ∀ φ ψ : 𝓢(ℂ, ℂ),
      ∫ z, (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z * ψ z =
        ∫ z, φ z * (beurlingL2 (ψ.toLp 2 volume) : ℂ → ℂ) z := by
    intro φ ψ
    have ht1 := tendsto_integral_beurlingTrunc_mul_schwartz φ ψ
    have ht2 : Tendsto (fun ε : ℝ => ∫ z, φ z * beurlingTrunc ε ψ z) (𝓝[Set.Ioi 0] 0)
        (𝓝 (∫ z, φ z * (beurlingL2 (ψ.toLp 2 volume) : ℂ → ℂ) z)) := by
      have hcomm1 : (fun ε => ∫ z, φ z * beurlingTrunc ε ψ z) =
          fun ε => ∫ z, beurlingTrunc ε ψ z * φ z := by ext ε; congr 1; ext z; ring
      have hcomm2 : ∫ z, φ z * (beurlingL2 (ψ.toLp 2 volume) : ℂ → ℂ) z =
          ∫ z, (beurlingL2 (ψ.toLp 2 volume) : ℂ → ℂ) z * φ z := by congr 1; ext z; ring
      rw [hcomm1, hcomm2]
      exact tendsto_integral_beurlingTrunc_mul_schwartz ψ φ
    have hev : (fun ε : ℝ => ∫ z, beurlingTrunc ε φ z * ψ z) =ᶠ[𝓝[Set.Ioi 0] 0]
        fun ε => ∫ z, φ z * beurlingTrunc ε ψ z := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact integral_beurlingTrunc_mul_eq_schwartz φ ψ hε
    exact tendsto_nhds_unique (ht1.congr' hev) ht2
  obtain ⟨φ, hφ_lim⟩ := exists_schwartz_tendsto_Lp (p := 2) (by norm_num) f
  obtain ⟨ψ, hψ_lim⟩ := exists_schwartz_tendsto_Lp (p := 2) (by norm_num) g
  have hbilin_cont : ∀ (u₁ u₂ v₁ v₂ : Lp (α := ℂ) ℂ 2 volume),
      ‖(∫ z, (u₁ : ℂ → ℂ) z * (v₁ : ℂ → ℂ) z) - ∫ z, (u₂ : ℂ → ℂ) z * (v₂ : ℂ → ℂ) z‖ ≤
        ‖u₁ - u₂‖ * ‖v₁‖ + ‖u₂‖ * ‖v₁ - v₂‖ := by
    intro u₁ u₂ v₁ v₂
    have hi1 : Integrable (fun z => (u₁ : ℂ → ℂ) z * (v₁ : ℂ → ℂ) z) volume :=
      (Lp.memLp u₁).integrable_mul (Lp.memLp v₁)
    have hi2 : Integrable (fun z => (u₂ : ℂ → ℂ) z * (v₂ : ℂ → ℂ) z) volume :=
      (Lp.memLp u₂).integrable_mul (Lp.memLp v₂)
    have hi3 : Integrable (fun z => ((u₁ - u₂ : Lp (α := ℂ) ℂ 2 volume) : ℂ → ℂ) z *
        (v₁ : ℂ → ℂ) z) volume := (Lp.memLp (u₁ - u₂)).integrable_mul (Lp.memLp v₁)
    have hi4 : Integrable (fun z => (u₂ : ℂ → ℂ) z *
        ((v₁ - v₂ : Lp (α := ℂ) ℂ 2 volume) : ℂ → ℂ) z) volume :=
      (Lp.memLp u₂).integrable_mul (Lp.memLp (v₁ - v₂))
    have hsplit : (∫ z, (u₁ : ℂ → ℂ) z * (v₁ : ℂ → ℂ) z) -
        (∫ z, (u₂ : ℂ → ℂ) z * (v₂ : ℂ → ℂ) z) =
        (∫ z, ((u₁ - u₂ : Lp (α := ℂ) ℂ 2 volume) : ℂ → ℂ) z * (v₁ : ℂ → ℂ) z) +
        (∫ z, (u₂ : ℂ → ℂ) z * ((v₁ - v₂ : Lp (α := ℂ) ℂ 2 volume) : ℂ → ℂ) z) := by
      rw [← integral_sub hi1 hi2, ← integral_add hi3 hi4]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u₁ u₂, Lp.coeFn_sub v₁ v₂] with z hu hv
      simp only [Pi.sub_apply] at hu hv
      rw [hu, hv]; ring
    rw [hsplit]
    have c1 := norm_integral_mul_le_eLpNorm_two (Lp.memLp (u₁ - u₂)) (Lp.memLp v₁)
    have c2 := norm_integral_mul_le_eLpNorm_two (Lp.memLp u₂) (Lp.memLp (v₁ - v₂))
    simp only [← Lp.norm_def] at c1 c2
    exact (norm_add_le _ _).trans (add_le_add c1 c2)
  have ht1 : Tendsto (fun n : ℕ =>
      ∫ z, (beurlingL2 ((φ n).toLp 2 volume) : ℂ → ℂ) z * ((ψ n).toLp 2 volume : ℂ → ℂ) z)
      atTop (𝓝 (∫ z, (beurlingL2 f : ℂ → ℂ) z * (g : ℂ → ℂ) z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero
      (g := fun n => ‖beurlingL2 ((φ n).toLp 2 volume) - beurlingL2 f‖ * ‖(ψ n).toLp 2 volume‖ +
        ‖beurlingL2 f‖ * ‖(ψ n).toLp 2 volume - g‖)
      (fun _ => norm_nonneg _) (fun n => hbilin_cont _ _ _ _) ?_
    have hB : Tendsto (fun n => ‖beurlingL2 ((φ n).toLp 2 volume) - beurlingL2 f‖) atTop (𝓝 0) := by
      simpa [← map_sub, beurlingL2.norm_map] using tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim
    have h1 := hB.mul hψ_lim.norm
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp hψ_lim).const_mul ‖beurlingL2 f‖
    simpa using h1.add h2
  have ht2 : Tendsto (fun n : ℕ =>
      ∫ z, ((φ n).toLp 2 volume : ℂ → ℂ) z * (beurlingL2 ((ψ n).toLp 2 volume) : ℂ → ℂ) z)
      atTop (𝓝 (∫ z, (f : ℂ → ℂ) z * (beurlingL2 g : ℂ → ℂ) z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero
      (g := fun n => ‖(φ n).toLp 2 volume - f‖ * ‖beurlingL2 ((ψ n).toLp 2 volume)‖ +
        ‖f‖ * ‖beurlingL2 ((ψ n).toLp 2 volume) - beurlingL2 g‖)
      (fun _ => norm_nonneg _) (fun n => hbilin_cont _ _ _ _) ?_
    have hBn : Tendsto (fun n => ‖beurlingL2 ((ψ n).toLp 2 volume)‖) atTop (𝓝 ‖beurlingL2 g‖) := by
      simpa [beurlingL2.norm_map] using hψ_lim.norm
    have hBd : Tendsto (fun n => ‖beurlingL2 ((ψ n).toLp 2 volume) - beurlingL2 g‖)
        atTop (𝓝 0) := by
      simpa [← map_sub, beurlingL2.norm_map] using tendsto_iff_norm_sub_tendsto_zero.mp hψ_lim
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim).mul hBn
    have h2 := hBd.const_mul ‖f‖
    simpa using h1.add h2
  have heq_n : ∀ n : ℕ,
      ∫ z, (beurlingL2 ((φ n).toLp 2 volume) : ℂ → ℂ) z * ((ψ n).toLp 2 volume : ℂ → ℂ) z =
        ∫ z, ((φ n).toLp 2 volume : ℂ → ℂ) z * (beurlingL2 ((ψ n).toLp 2 volume) : ℂ → ℂ) z := by
    intro n
    have h1 : ∫ z, (beurlingL2 ((φ n).toLp 2 volume) : ℂ → ℂ) z *
        ((ψ n).toLp 2 volume : ℂ → ℂ) z =
        ∫ z, (beurlingL2 ((φ n).toLp 2 volume) : ℂ → ℂ) z * (ψ n) z := by
      refine integral_congr_ae ?_
      filter_upwards [SchwartzMap.coeFn_toLp (ψ n) 2 volume] with z hz
      rw [hz]
    have h2 : ∫ z, ((φ n).toLp 2 volume : ℂ → ℂ) z *
        (beurlingL2 ((ψ n).toLp 2 volume) : ℂ → ℂ) z =
        ∫ z, (φ n) z * (beurlingL2 ((ψ n).toLp 2 volume) : ℂ → ℂ) z := by
      refine integral_congr_ae ?_
      filter_upwards [SchwartzMap.coeFn_toLp (φ n) 2 volume] with z hz
      rw [hz]
    rw [h1, h2, hsch (φ n) (ψ n)]
  have ht1' : Tendsto (fun n : ℕ =>
      ∫ z, ((φ n).toLp 2 volume : ℂ → ℂ) z * (beurlingL2 ((ψ n).toLp 2 volume) : ℂ → ℂ) z)
      atTop (𝓝 (∫ z, (beurlingL2 f : ℂ → ℂ) z * (g : ℂ → ℂ) z)) := by
    simpa [heq_n] using ht1
  exact tendsto_nhds_unique ht1' ht2

/-! ### Section 3: 2D Hardy--Littlewood maximal function and 2D dyadic CZ decomposition -/

open MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal in
private lemma volume_ball_complex_pos {z : ℂ} {r : ℝ} (hr : 0 < r) :
    0 < volume (Metric.ball z r) := by
  rw [Complex.volume_ball]
  exact ENNReal.mul_pos (pow_ne_zero 2 (by simpa using hr))
    (ENNReal.coe_ne_zero.2 (NNReal.coe_ne_zero.1 Real.pi_pos.ne'))

private lemma volume_ball_complex_ne_top (z : ℂ) (r : ℝ) :
    volume (Metric.ball z r) ≠ ∞ := by
  rw [Complex.volume_ball]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top

private lemma volume_ball_complex_mul (z : ℂ) {r c : ℝ} (hc : 0 ≤ c) :
    volume (Metric.ball z (c * r)) = ENNReal.ofReal (c ^ 2) * volume (Metric.ball z r) := by
  rw [Complex.volume_ball, Complex.volume_ball, ENNReal.ofReal_mul hc, mul_pow,
    ← ENNReal.ofReal_pow hc 2, mul_assoc]

private lemma volume_closedBall_complex (z : ℂ) (r : ℝ) :
    volume (Metric.closedBall z r) = ENNReal.ofReal r ^ 2 * NNReal.pi := by
  rw [Measure.addHaar_closedBall_eq_addHaar_ball, Complex.volume_ball]

private noncomputable def hlMaximal (f : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // 0 < r}, ⨍⁻ w in Metric.ball z r.1, ‖f w‖ₑ ∂volume

private lemma isOpen_lt_hlMaximal (f : ℂ → ℂ) (c : ℝ≥0∞) :
    IsOpen {z : ℂ | c < hlMaximal f z} := by
  rcases eq_or_ne c ∞ with rfl | hc
  · have : {z : ℂ | (∞ : ℝ≥0∞) < hlMaximal f z} = ∅ := by ext z; simp
    rw [this]; exact isOpen_empty
  rw [Metric.isOpen_iff]
  intro z hz
  simp only [mem_ofPred_eq, hlMaximal, lt_iSup_iff] at hz
  obtain ⟨⟨r, hr⟩, hcr⟩ := hz
  rw [setLAverage_eq, ENNReal.lt_div_iff_mul_lt (Or.inl (volume_ball_complex_pos hr).ne')
    (Or.inl (volume_ball_complex_ne_top z r))] at hcr
  set I := ∫⁻ w in Metric.ball z r, ‖f w‖ₑ
  have htend_s : Tendsto ENNReal.ofReal (𝓝 r) (𝓝 (ENNReal.ofReal r)) :=
    ENNReal.continuous_ofReal.tendsto r
  have htend_sq : Tendsto (fun s : ℝ => ENNReal.ofReal s ^ 2) (𝓝 r)
      (𝓝 (ENNReal.ofReal r ^ 2)) := by
    simpa [sq] using ENNReal.Tendsto.mul htend_s (Or.inr ENNReal.ofReal_ne_top)
      htend_s (Or.inr ENNReal.ofReal_ne_top)
  have htend0 : Tendsto (fun s : ℝ => ENNReal.ofReal s ^ 2 * (NNReal.pi : ℝ≥0∞))
      (𝓝 r) (𝓝 (ENNReal.ofReal r ^ 2 * (NNReal.pi : ℝ≥0∞))) :=
    ENNReal.Tendsto.mul_const htend_sq (Or.inr ENNReal.coe_ne_top)
  have htend : Tendsto (fun s : ℝ => c * (ENNReal.ofReal s ^ 2 * (NNReal.pi : ℝ≥0∞)))
      (𝓝 r) (𝓝 (c * volume (Metric.ball z r))) := by
    rw [Complex.volume_ball]
    exact ENNReal.Tendsto.const_mul htend0 (Or.inr hc)
  have hopen : {s : ℝ | c * (ENNReal.ofReal s ^ 2 * (NNReal.pi : ℝ≥0∞)) < I} ∈ 𝓝 r :=
    htend (isOpen_Iio.mem_nhds hcr)
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.1 hopen
  refine ⟨δ / 2, half_pos hδ, fun z' hz' => ?_⟩
  have hr' : 0 < r + δ / 2 := by linarith
  have hmem' : r + δ / 2 ∈ Metric.ball r δ := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    linarith
  have hlt' : c * volume (Metric.ball z' (r + δ / 2)) < I := by
    rw [Complex.volume_ball]
    exact hδball hmem'
  have hsub : Metric.ball z r ⊆ Metric.ball z' (r + δ / 2) := by
    intro w hw
    rw [Metric.mem_ball] at hw hz' ⊢
    calc dist w z' ≤ dist w z + dist z z' := dist_triangle w z z'
      _ = dist w z + dist z' z := by rw [dist_comm z z']
      _ < r + δ / 2 := add_lt_add hw hz'
  have hle : I ≤ ∫⁻ w in Metric.ball z' (r + δ / 2), ‖f w‖ₑ := lintegral_mono_set hsub
  simp only [mem_ofPred_eq, hlMaximal, lt_iSup_iff]
  refine ⟨⟨r + δ / 2, hr'⟩, ?_⟩
  rw [setLAverage_eq, ENNReal.lt_div_iff_mul_lt (Or.inl (volume_ball_complex_pos hr').ne')
    (Or.inl (volume_ball_complex_ne_top z' (r + δ / 2)))]
  exact hlt'.trans_le hle

private lemma measurable_hlMaximal (f : ℂ → ℂ) : Measurable (hlMaximal f) :=
  measurable_of_Ioi fun c => (isOpen_lt_hlMaximal f c).measurableSet

private theorem hlMaximal_weak_one_one (f : ℂ → ℂ) (c : ℝ≥0∞) :
    c * volume {z : ℂ | c < hlMaximal f z} ≤ 16 * ∫⁻ w, ‖f w‖ₑ := by
  classical
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  rcases eq_or_ne c ∞ with rfl | hct
  · have : {z : ℂ | (∞ : ℝ≥0∞) < hlMaximal f z} = ∅ := by ext z; simp
    rw [this]; simp
  set E : ℕ → Set ℂ := fun n =>
    {z : ℂ | ∃ r : ℝ, 0 < r ∧ r ≤ (n : ℝ) ∧ c < ⨍⁻ w in Metric.ball z r, ‖f w‖ₑ ∂volume} with hE
  have hU : {z : ℂ | c < hlMaximal f z} = ⋃ n : ℕ, E n := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, hE, hlMaximal, lt_iSup_iff]
    constructor
    · rintro ⟨⟨r, hr⟩, hcr⟩
      obtain ⟨n, hn⟩ := exists_nat_ge r
      exact ⟨n, r, hr, hn, hcr⟩
    · rintro ⟨n, r, hr, -, hcr⟩
      exact ⟨⟨r, hr⟩, hcr⟩
  have hmono : Monotone E := by
    intro m n hmn z ⟨r, hr, hrm, hcr⟩
    exact ⟨r, hr, hrm.trans (Nat.cast_le.2 hmn), hcr⟩
  rw [hU, hmono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun n => ?_
  choose r hr_pos hr_le hcr using fun z (hz : z ∈ E n) => hz
  let r' : ℂ → ℝ := fun z => if h : z ∈ E n then r z h else 0
  have hr'_le : ∀ z ∈ E n, r' z ≤ (n : ℝ) := fun z hz => by
    simp only [r', hz, ↓reduceDIte]; exact hr_le z hz
  obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball (E n) id r' (n : ℝ) hr'_le 4
      (by norm_num)
  simp only [id_eq] at hu_disj hu_cov
  have hu_pos : ∀ b ∈ u, 0 < r' b := fun b hb => by
    simp only [r', hu_sub hb, ↓reduceDIte]; exact hr_pos b (hu_sub hb)
  have hu_count : u.Countable := hu_disj.countable_of_isOpen
    (fun b _ => Metric.isOpen_ball) (fun b hb => ⟨b, Metric.mem_ball_self (hu_pos b hb)⟩)
  have hcov : E n ⊆ ⋃ b ∈ u, Metric.ball b (4 * r' b) := by
    intro z hz
    obtain ⟨b, hb, hsub⟩ := hu_cov z hz
    refine mem_biUnion hb (hsub ?_)
    have hzpos : 0 < r' z := by simp only [r', hz, ↓reduceDIte]; exact hr_pos z hz
    exact Metric.mem_ball_self hzpos
  calc c * volume (E n)
      ≤ c * volume (⋃ b ∈ u, Metric.ball b (4 * r' b)) := by gcongr
    _ ≤ c * ∑' b : u, volume (Metric.ball (b : ℂ) (4 * r' b)) := by
        gcongr
        exact measure_biUnion_le volume hu_count (fun b => Metric.ball b (4 * r' b))
    _ = ∑' b : u, c * volume (Metric.ball (b : ℂ) (4 * r' b)) := by
        rw [ENNReal.tsum_mul_left]
    _ = ∑' b : u, 16 * (c * volume (Metric.ball (b : ℂ) (r' b))) := by
        refine tsum_congr fun b => ?_
        rw [volume_ball_complex_mul (b : ℂ) (by norm_num)]
        have h16 : ENNReal.ofReal ((4 : ℝ) ^ 2) = 16 := by norm_num
        rw [h16]; ring
    _ = 16 * ∑' b : u, c * volume (Metric.ball (b : ℂ) (r' b)) := by
        rw [ENNReal.tsum_mul_left]
    _ ≤ 16 * ∑' b : u, ∫⁻ w in Metric.ball (b : ℂ) (r' b), ‖f w‖ₑ := by
        gcongr with b
        have hcb := hcr b.1 (hu_sub b.2)
        have hrb : r' b.1 = r b.1 (hu_sub b.2) := by simp only [r', hu_sub b.2, ↓reduceDIte]
        rw [hrb]
        rw [setLAverage_eq, ENNReal.lt_div_iff_mul_lt
          (Or.inl (volume_ball_complex_pos (hr_pos b.1 (hu_sub b.2))).ne')
          (Or.inl (volume_ball_complex_ne_top b.1 _))] at hcb
        exact hcb.le
    _ = 16 * ∫⁻ w in ⋃ b ∈ u, Metric.ball b (r' b), ‖f w‖ₑ := by
        rw [lintegral_biUnion hu_count (fun b _ => Metric.isOpen_ball.measurableSet) hu_disj]
    _ ≤ 16 * ∫⁻ w, ‖f w‖ₑ := by
        gcongr; exact Measure.restrict_le_self

private theorem lintegral_rpow_eq_lintegral_volume_mul_complex {M : ℂ → ℝ≥0∞}
    (hM : Measurable M) {p : ℝ} (hp : 0 < p) :
    ∫⁻ z, M z ^ p =
      ∫⁻ t in Ioi (0 : ℝ), volume {z : ℂ | ENNReal.ofReal t < M z} *
        ENNReal.ofReal (p * t ^ (p - 1)) := by
  have hFm : Measurable fun t : ℝ => ENNReal.ofReal (p * t ^ (p - 1)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _))
  simp_rw [MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal.rpow_eq_lintegral (M _) hp]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun t => ?_
    have : (fun z : ℂ => {t : ℝ | ENNReal.ofReal t < M z}.indicator
        (fun t => ENNReal.ofReal (p * t ^ (p - 1))) t) =
        {z : ℂ | ENNReal.ofReal t < M z}.indicator
          (fun _ => ENNReal.ofReal (p * t ^ (p - 1))) := by
      ext z; simp [Set.indicator_apply]
    rw [this, lintegral_indicator_const (measurableSet_lt measurable_const hM), mul_comm]
  · apply Measurable.aemeasurable
    have hs : MeasurableSet {u : ℂ × ℝ | ENNReal.ofReal u.2 < M u.1} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hM.comp measurable_fst)
    have : Function.uncurry (fun (z : ℂ) (t : ℝ) => {t : ℝ | ENNReal.ofReal t < M z}.indicator
        (fun t => ENNReal.ofReal (p * t ^ (p - 1))) t) =
        {u : ℂ × ℝ | ENNReal.ofReal u.2 < M u.1}.indicator
          (fun u => ENNReal.ofReal (p * u.2 ^ (p - 1))) := by
      ext ⟨z, t⟩; simp [Set.indicator_apply]
    rw [this]
    exact (hFm.comp measurable_snd).indicator hs

private theorem hlMaximal_le_indicator_add (f : ℂ → ℂ) (s : ℝ≥0∞) (z : ℂ) :
    hlMaximal f z ≤ hlMaximal ({w : ℂ | s < ‖f w‖ₑ}.indicator f) z + s := by
  refine iSup_le fun ⟨r, hr⟩ => ?_
  set B := Metric.ball z r
  have hle : ∫⁻ w in B, ‖f w‖ₑ ≤
      ∫⁻ w in B, (‖({w : ℂ | s < ‖f w‖ₑ}.indicator f) w‖ₑ + s) := by
    refine lintegral_mono fun w => ?_
    by_cases h : s < ‖f w‖ₑ
    · rw [indicator_of_mem (show w ∈ {w : ℂ | s < ‖f w‖ₑ} from h)]
      exact le_self_add
    · rw [indicator_of_notMem (show w ∉ {w : ℂ | s < ‖f w‖ₑ} from h), eNorm_zero, zero_add]
      exact not_lt.1 h
  rw [lintegral_add_right _ measurable_const, setLIntegral_const] at hle
  calc ⨍⁻ w in B, ‖f w‖ₑ ∂volume
      = (∫⁻ w in B, ‖f w‖ₑ) / volume B := setLAverage_eq _ _ _
    _ ≤ ((∫⁻ w in B, ‖({w : ℂ | s < ‖f w‖ₑ}.indicator f) w‖ₑ) + s * volume B) / volume B :=
        ENNReal.div_le_div_right hle _
    _ = ⨍⁻ w in B, ‖({w : ℂ | s < ‖f w‖ₑ}.indicator f) w‖ₑ ∂volume + s := by
        rw [setLAverage_eq, ENNReal.add_div,
          ENNReal.mul_div_cancel_right (volume_ball_complex_pos hr).ne'
            (volume_ball_complex_ne_top z r)]
    _ ≤ hlMaximal ({w : ℂ | s < ‖f w‖ₑ}.indicator f) z + s := by
        gcongr
        exact le_iSup (fun r : {r : ℝ // 0 < r} =>
          ⨍⁻ w in Metric.ball z r.1, ‖({w : ℂ | s < ‖f w‖ₑ}.indicator f) w‖ₑ ∂volume) ⟨r, hr⟩

private theorem lintegral_rpow_hlMaximal_le {f : ℂ → ℂ} (hf : AEMeasurable (fun w => ‖f w‖ₑ))
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ z, hlMaximal f z ^ p ≤
      ENNReal.ofReal (16 * (2 ^ p * p / (p - 1))) * ∫⁻ w, ‖f w‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have hstep : ∀ t ∈ Ioi (0 : ℝ),
      volume {z : ℂ | ENNReal.ofReal t < hlMaximal f z} * ENNReal.ofReal (p * t ^ (p - 1)) ≤
        16 * ∫⁻ w, {w : ℂ | ENNReal.ofReal (t / 2) < ‖f w‖ₑ}.indicator (fun w => ‖f w‖ₑ) w *
          ENNReal.ofReal (2 * p * t ^ (p - 2)) := by
    intro t ht
    have ht2 : 0 < t / 2 := half_pos ht
    have hs0 : ENNReal.ofReal (t / 2) ≠ 0 := by simpa using ht2
    have h2s : ENNReal.ofReal t = 2 * ENNReal.ofReal (t / 2) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    set g : ℂ → ℂ := {w : ℂ | ENNReal.ofReal (t / 2) < ‖f w‖ₑ}.indicator f with hg
    have hsub : {z : ℂ | ENNReal.ofReal t < hlMaximal f z} ⊆
        {z : ℂ | ENNReal.ofReal (t / 2) < hlMaximal g z} := by
      intro z hz
      simp only [mem_ofPred_eq] at hz ⊢
      by_contra h
      push Not at h
      have h1 : hlMaximal g z + ENNReal.ofReal (t / 2) ≤
          ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := add_le_add h le_rfl
      have h2 := (hlMaximal_le_indicator_add f (ENNReal.ofReal (t / 2)) z).trans h1
      rw [h2s, two_mul] at hz
      exact (hz.trans_le h2).false
    have hweak : volume {z : ℂ | ENNReal.ofReal (t / 2) < hlMaximal g z} ≤
        (ENNReal.ofReal (t / 2))⁻¹ * (16 * ∫⁻ w, ‖g w‖ₑ) := by
      calc volume {z : ℂ | ENNReal.ofReal (t / 2) < hlMaximal g z}
          = (ENNReal.ofReal (t / 2))⁻¹ * (ENNReal.ofReal (t / 2) *
              volume {z : ℂ | ENNReal.ofReal (t / 2) < hlMaximal g z}) :=
            (ENNReal.inv_mul_cancel_left hs0 ENNReal.ofReal_ne_top).symm
        _ ≤ (ENNReal.ofReal (t / 2))⁻¹ * (16 * ∫⁻ w, ‖g w‖ₑ) :=
            mul_le_mul_of_nonneg_left (hlMaximal_weak_one_one g (ENNReal.ofReal (t / 2))) zero_le
    have hg_norm : ∀ w, ‖g w‖ₑ =
        {w : ℂ | ENNReal.ofReal (t / 2) < ‖f w‖ₑ}.indicator (fun w => ‖f w‖ₑ) w := by
      intro w
      by_cases hw : ENNReal.ofReal (t / 2) < ‖f w‖ₑ
      · simp [hg, indicator_of_mem (show w ∈ {w : ℂ | ENNReal.ofReal (t / 2) < ‖f w‖ₑ} from hw)]
      · simp [hg, indicator_of_notMem (show w ∉ {w : ℂ | ENNReal.ofReal (t / 2) < ‖f w‖ₑ} from hw)]
    have hinv : (ENNReal.ofReal (t / 2))⁻¹ * ENNReal.ofReal (p * t ^ (p - 1)) =
        ENNReal.ofReal (2 * p * t ^ (p - 2)) := by
      rw [← ENNReal.ofReal_inv_of_pos ht2, ← ENNReal.ofReal_mul (inv_nonneg.2 ht2.le)]
      congr 1
      have : t ^ (p - 1) = t ^ (p - 2) * t := by
        rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add ht, Real.rpow_one]
      rw [this]
      have ht0 : t ≠ 0 := ht.ne'
      field_simp
    calc volume {z : ℂ | ENNReal.ofReal t < hlMaximal f z} * ENNReal.ofReal (p * t ^ (p - 1))
        ≤ ((ENNReal.ofReal (t / 2))⁻¹ * (16 * ∫⁻ w, ‖g w‖ₑ)) *
            ENNReal.ofReal (p * t ^ (p - 1)) := by gcongr; exact (measure_mono hsub).trans hweak
      _ = 16 * ((∫⁻ w, ‖g w‖ₑ) * ((ENNReal.ofReal (t / 2))⁻¹ *
            ENNReal.ofReal (p * t ^ (p - 1)))) := by ring
      _ = 16 * ∫⁻ w, {w : ℂ | ENNReal.ofReal (t / 2) < ‖f w‖ₑ}.indicator (fun w => ‖f w‖ₑ) w *
            ENNReal.ofReal (2 * p * t ^ (p - 2)) := by
          simp_rw [hinv, hg_norm, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have hH : Measurable fun z : ℝ × ℝ≥0∞ =>
      {z : ℝ × ℝ≥0∞ | ENNReal.ofReal (z.1 / 2) < z.2}.indicator (fun z => z.2) z *
        ENNReal.ofReal (2 * p * z.1 ^ (p - 2)) := by
    refine Measurable.mul (measurable_snd.indicator ?_) ?_
    · exact measurableSet_lt (ENNReal.measurable_ofReal.comp
        (measurable_fst.div_const 2)) measurable_snd
    · exact ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_fst.pow_const _))
  have hΦm : AEMeasurable (Function.uncurry fun (t : ℝ) (w : ℂ) =>
      {w : ℂ | ENNReal.ofReal (t / 2) < ‖f w‖ₑ}.indicator (fun w => ‖f w‖ₑ) w *
        ENNReal.ofReal (2 * p * t ^ (p - 2))) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have := hH.comp_aemeasurable (measurable_fst.aemeasurable.prodMk hf.comp_snd)
      (μ := (volume.restrict (Ioi (0 : ℝ))).prod volume)
    refine this.congr (Eventually.of_forall fun ⟨t, w⟩ => ?_)
    simp [Set.indicator_apply]
  calc ∫⁻ z, hlMaximal f z ^ p
      = ∫⁻ t in Ioi (0 : ℝ), volume {z : ℂ | ENNReal.ofReal t < hlMaximal f z} *
          ENNReal.ofReal (p * t ^ (p - 1)) :=
        lintegral_rpow_eq_lintegral_volume_mul_complex (measurable_hlMaximal f) hp0
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), 16 * ∫⁻ w,
          {w : ℂ | ENNReal.ofReal (t / 2) < ‖f w‖ₑ}.indicator (fun w => ‖f w‖ₑ) w *
            ENNReal.ofReal (2 * p * t ^ (p - 2)) :=
        setLIntegral_mono' measurableSet_Ioi hstep
    _ = 16 * ∫⁻ t in Ioi (0 : ℝ), ∫⁻ w,
          {w : ℂ | ENNReal.ofReal (t / 2) < ‖f w‖ₑ}.indicator (fun w => ‖f w‖ₑ) w *
            ENNReal.ofReal (2 * p * t ^ (p - 2)) :=
        lintegral_const_mul' _ _ (by norm_num)
    _ = 16 * ∫⁻ w, ∫⁻ t in Ioi (0 : ℝ),
          {w : ℂ | ENNReal.ofReal (t / 2) < ‖f w‖ₑ}.indicator (fun w => ‖f w‖ₑ) w *
            ENNReal.ofReal (2 * p * t ^ (p - 2)) := by
        rw [lintegral_lintegral_swap hΦm]
    _ ≤ 16 * ∫⁻ w, ENNReal.ofReal (2 ^ p * p / (p - 1)) * ‖f w‖ₑ ^ p := by
        gcongr with w
        refine le_of_eq_of_le ?_
          (MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal.lintegral_indicator_mul_le
            ‖f w‖ₑ hp)
        refine lintegral_congr fun t => ?_
        simp [Set.indicator_apply]
    _ = ENNReal.ofReal (16 * (2 ^ p * p / (p - 1))) * ∫⁻ w, ‖f w‖ₑ ^ p := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_ofNat 16, ← ENNReal.ofReal_mul (by norm_num)]

/-! #### 2D Dyadic squares and 2D Calderón--Zygmund decomposition -/

open MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal in
private noncomputable def dyadicSquare (k : ℤ) (m : ℤ × ℤ) : Set ℂ :=
  {z : ℂ | z.re ∈ dyadicInterval k m.1 ∧ z.im ∈ dyadicInterval k m.2}

open MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal in
private noncomputable def dyadicIndex2D (k : ℤ) (z : ℂ) : ℤ × ℤ :=
  (dyadicIndex k z.re, dyadicIndex k z.im)

private lemma mem_dyadicSquare_iff {k : ℤ} {m : ℤ × ℤ} {z : ℂ} :
    z ∈ dyadicSquare k m ↔ dyadicIndex2D k z = m := by
  simp only [dyadicSquare, dyadicIndex2D, mem_ofPred_eq, Prod.ext_iff,
    MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal.mem_dyadicInterval_iff]

private lemma measurable_dyadicIndex2D (k : ℤ) : Measurable (dyadicIndex2D k) :=
  (MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal.measurable_dyadicIndex k |>.comp
    Complex.continuous_re.measurable).prodMk
    (MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal.measurable_dyadicIndex k |>.comp
      Complex.continuous_im.measurable)

private lemma measurableSet_dyadicSquare (k : ℤ) (m : ℤ × ℤ) :
    MeasurableSet (dyadicSquare k m) :=
  (MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal.measurableSet_dyadicInterval k m.1
    |>.preimage Complex.continuous_re.measurable).inter
    (MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal.measurableSet_dyadicInterval k m.2
      |>.preimage Complex.continuous_im.measurable)

private lemma volume_dyadicSquare (k : ℤ) (m : ℤ × ℤ) :
    volume (dyadicSquare k m) = ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹ ^ 2) := by
  have hpre : dyadicSquare k m =
      Complex.measurableEquivRealProd ⁻¹'
        (MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal.dyadicInterval k m.1 ×ˢ
          MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal.dyadicInterval k m.2) := by
    ext z; simp [dyadicSquare]
  rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal.measurableSet_dyadicInterval k m.1).prod
      (MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal.measurableSet_dyadicInterval k m.2)
      |>.nullMeasurableSet),
    Measure.volume_eq_prod, Measure.prod_prod,
    MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal.volume_dyadicInterval,
    MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal.volume_dyadicInterval,
    ← pow_two, ← ENNReal.ofReal_pow (by positivity)]

private lemma volume_dyadicSquare_pos (k : ℤ) (m : ℤ × ℤ) :
    0 < volume (dyadicSquare k m) := by
  rw [volume_dyadicSquare]
  exact ENNReal.ofReal_pos.2 (pow_pos (inv_pos.2 (zpow_pos two_pos k)) 2)

private lemma volume_dyadicSquare_ne_top (k : ℤ) (m : ℤ × ℤ) :
    volume (dyadicSquare k m) ≠ ∞ := by
  rw [volume_dyadicSquare]; exact ENNReal.ofReal_ne_top

private lemma dyadicIndex2D_eq_of_le {j k : ℤ} (hjk : j ≤ k) {z w : ℂ}
    (h : dyadicIndex2D k z = dyadicIndex2D k w) :
    dyadicIndex2D j z = dyadicIndex2D j w := by
  simp only [dyadicIndex2D, Prod.ext_iff] at h ⊢
  exact ⟨MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal.dyadicIndex_eq_of_le hjk h.1,
    MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal.dyadicIndex_eq_of_le hjk h.2⟩

private lemma dyadicSquare_subset_parent (k : ℤ) (z : ℂ) :
    dyadicSquare k (dyadicIndex2D k z) ⊆ dyadicSquare (k - 1) (dyadicIndex2D (k - 1) z) := by
  intro w hw
  rw [mem_dyadicSquare_iff] at hw ⊢
  exact dyadicIndex2D_eq_of_le (by omega) hw

private noncomputable def dyadicCenter (k : ℤ) (m : ℤ × ℤ) : ℂ :=
  ⟨((m.1 : ℝ) + 1 / 2) / (2 : ℝ) ^ k, ((m.2 : ℝ) + 1 / 2) / (2 : ℝ) ^ k⟩

private lemma norm_sub_dyadicCenter_le {k : ℤ} {m : ℤ × ℤ} {w : ℂ}
    (hw : w ∈ dyadicSquare k m) :
    ‖w - dyadicCenter k m‖ ≤ ((2 : ℝ) ^ k)⁻¹ := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hre := hw.1
  have him := hw.2
  rw [MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal.dyadicInterval, mem_Ico] at hre him
  have h1 : |w.re - (dyadicCenter k m).re| ≤ ((2 : ℝ) ^ k)⁻¹ / 2 := by
    rw [abs_le, dyadicCenter]
    have hadd : ((m.1 : ℝ) + 1 / 2) / (2 : ℝ) ^ k =
        (m.1 : ℝ) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ / 2 := by field_simp
    have hadd1 : ((m.1 : ℝ) + 1) / (2 : ℝ) ^ k =
        (m.1 : ℝ) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by field_simp
    constructor <;> linarith [hre.1, hre.2, hadd, hadd1]
  have h2' : |w.im - (dyadicCenter k m).im| ≤ ((2 : ℝ) ^ k)⁻¹ / 2 := by
    rw [abs_le, dyadicCenter]
    have hadd : ((m.2 : ℝ) + 1 / 2) / (2 : ℝ) ^ k =
        (m.2 : ℝ) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ / 2 := by field_simp
    have hadd1 : ((m.2 : ℝ) + 1) / (2 : ℝ) ^ k =
        (m.2 : ℝ) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by field_simp
    constructor <;> linarith [him.1, him.2, hadd, hadd1]
  have hsq : ‖w - dyadicCenter k m‖ ^ 2 ≤ (((2 : ℝ) ^ k)⁻¹) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    have s1 : (w.re - (dyadicCenter k m).re) ^ 2 ≤ (((2 : ℝ) ^ k)⁻¹ / 2) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (w.re - (dyadicCenter k m).re)]) h1
    have s2 : (w.im - (dyadicCenter k m).im) ^ 2 ≤ (((2 : ℝ) ^ k)⁻¹ / 2) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (w.im - (dyadicCenter k m).im)]) h2'
    nlinarith [sq_nonneg ((2 : ℝ) ^ k)⁻¹]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma norm_sub_le_of_mem_dyadicSquare {k : ℤ} {m : ℤ × ℤ} {z w : ℂ}
    (hz : z ∈ dyadicSquare k m) (hw : w ∈ dyadicSquare k m) :
    ‖w - z‖ ≤ 2 * ((2 : ℝ) ^ k)⁻¹ := by
  calc ‖w - z‖ = ‖(w - dyadicCenter k m) - (z - dyadicCenter k m)‖ := by ring_nf
    _ ≤ ‖w - dyadicCenter k m‖ + ‖z - dyadicCenter k m‖ := norm_sub_le _ _
    _ ≤ ((2 : ℝ) ^ k)⁻¹ + ((2 : ℝ) ^ k)⁻¹ :=
        add_le_add (norm_sub_dyadicCenter_le hw) (norm_sub_dyadicCenter_le hz)
    _ = 2 * ((2 : ℝ) ^ k)⁻¹ := by ring

private noncomputable def dyadicAverage2D (k : ℤ) (f : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  ⨍⁻ w in dyadicSquare k (dyadicIndex2D k z), ‖f w‖ₑ ∂volume

private noncomputable def dyadicMaximal2D (f : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  ⨆ k : ℤ, dyadicAverage2D k f z

private lemma dyadicAverage2D_congr {k : ℤ} (f : ℂ → ℂ) {z w : ℂ}
    (h : dyadicIndex2D k z = dyadicIndex2D k w) :
    dyadicAverage2D k f z = dyadicAverage2D k f w := by
  rw [dyadicAverage2D, dyadicAverage2D, h]

private lemma measurable_dyadicAverage2D (k : ℤ) (f : ℂ → ℂ) :
    Measurable (dyadicAverage2D k f) := by
  have : dyadicAverage2D k f =
      (fun m : ℤ × ℤ => ⨍⁻ w in dyadicSquare k m, ‖f w‖ₑ ∂volume) ∘ dyadicIndex2D k := rfl
  rw [this]
  exact (measurable_of_countable _).comp (measurable_dyadicIndex2D k)

private lemma measurable_dyadicMaximal2D (f : ℂ → ℂ) : Measurable (dyadicMaximal2D f) :=
  Measurable.iSup fun k => measurable_dyadicAverage2D k f

private lemma dyadicAverage2D_add_le (k : ℤ) {f g : ℂ → ℂ}
    (hf : AEMeasurable (fun w => ‖f w‖ₑ) volume) (z : ℂ) :
    dyadicAverage2D k (f + g) z ≤ dyadicAverage2D k f z + dyadicAverage2D k g z := by
  simp only [dyadicAverage2D, setLAverage_eq]
  rw [← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  calc ∫⁻ w in dyadicSquare k (dyadicIndex2D k z), ‖(f + g) w‖ₑ
      ≤ ∫⁻ w in dyadicSquare k (dyadicIndex2D k z), (‖f w‖ₑ + ‖g w‖ₑ) :=
        lintegral_mono fun w => eNorm_add_le (f w) (g w)
    _ = (∫⁻ w in dyadicSquare k (dyadicIndex2D k z), ‖f w‖ₑ) +
          (∫⁻ w in dyadicSquare k (dyadicIndex2D k z), ‖g w‖ₑ) :=
        lintegral_add_left' hf.restrict _

private lemma dyadicMaximal2D_add_le {f g : ℂ → ℂ}
    (hf : AEMeasurable (fun w => ‖f w‖ₑ) volume) (z : ℂ) :
    dyadicMaximal2D (f + g) z ≤ dyadicMaximal2D f z + dyadicMaximal2D g z := by
  refine iSup_le fun k => (dyadicAverage2D_add_le k hf z).trans ?_
  exact add_le_add (le_iSup (fun j => dyadicAverage2D j f z) k)
    (le_iSup (fun j => dyadicAverage2D j g z) k)

private lemma mul_volume_preimage_dyadic2D_le {f : ℂ → ℂ} {k : ℤ} {T : Set (ℤ × ℤ)} {c : ℝ≥0∞}
    (hT : ∀ m ∈ T, c < ⨍⁻ w in dyadicSquare k m, ‖f w‖ₑ ∂volume) :
    c * volume (dyadicIndex2D k ⁻¹' T) ≤ ∫⁻ w in dyadicIndex2D k ⁻¹' T, ‖f w‖ₑ := by
  have hU : dyadicIndex2D k ⁻¹' T = ⋃ m ∈ T, dyadicSquare k m := by
    ext z; simp [mem_dyadicSquare_iff]
  have hd : T.PairwiseDisjoint (dyadicSquare k) := by
    intro m _ m' _ hmm'
    rw [Function.onFun, Set.disjoint_left]
    intro z hz hz'
    rw [mem_dyadicSquare_iff] at hz hz'
    exact hmm' (hz.symm.trans hz')
  rw [hU, measure_biUnion T.to_countable hd (fun m _ => measurableSet_dyadicSquare k m),
    lintegral_biUnion T.to_countable (fun m _ => measurableSet_dyadicSquare k m) hd,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun m => ?_
  have h := (hT m m.2).le
  rwa [setLAverage_eq, ENNReal.le_div_iff_mul_le (Or.inl (volume_dyadicSquare_pos k m).ne')
    (Or.inl (volume_dyadicSquare_ne_top k m))] at h

private lemma mul_volume_window2D_le (f : ℂ → ℂ) (c : ℝ≥0∞) (a b : ℤ) :
    c * volume {z : ℂ | ∃ k ∈ Finset.Icc a b, c < dyadicAverage2D k f z} ≤
      ∫⁻ w in {z : ℂ | ∃ k ∈ Finset.Icc a b, c < dyadicAverage2D k f z}, ‖f w‖ₑ := by
  classical
  set S : ℤ → Set ℂ := fun k =>
    {z : ℂ | c < dyadicAverage2D k f z ∧ ∀ j ∈ Finset.Ico a k, dyadicAverage2D j f z ≤ c} with hS
  have hU : {z : ℂ | ∃ k ∈ Finset.Icc a b, c < dyadicAverage2D k f z} =
      ⋃ k ∈ Finset.Icc a b, S k := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, hS]
    constructor
    · rintro ⟨k, hk, hc⟩
      set F := (Finset.Icc a b).filter (fun j => c < dyadicAverage2D j f z)
      have hF : F.Nonempty := ⟨k, Finset.mem_filter.2 ⟨hk, hc⟩⟩
      have hmin := Finset.mem_filter.1 (Finset.min'_mem F hF)
      refine ⟨F.min' hF, hmin.1, hmin.2, fun j hj => ?_⟩
      by_contra hlt
      push Not at hlt
      have h1 := Finset.mem_Icc.1 hmin.1
      have h2 := Finset.mem_Ico.1 hj
      have hjF : j ∈ F := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h2.1, by omega⟩, hlt⟩
      have := F.min'_le j hjF
      omega
    · rintro ⟨k, hk, hc, -⟩; exact ⟨k, hk, hc⟩
  have hd : (↑(Finset.Icc a b) : Set ℤ).PairwiseDisjoint S := by
    intro k hk k' hk' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨hz, hz'⟩ ⟨hw, hw'⟩
    have hk1 := Finset.mem_Icc.1 hk
    have hk2 := Finset.mem_Icc.1 hk'
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd (hw' k (Finset.mem_Ico.2 ⟨hk1.1, h⟩)) (not_le.2 hz)
    · exact absurd (hz' k' (Finset.mem_Ico.2 ⟨hk2.1, h⟩)) (not_le.2 hw)
  have hSe : ∀ k, S k = dyadicIndex2D k ⁻¹' (dyadicIndex2D k '' S k) := by
    intro k
    refine (subset_preimage_image _ _).antisymm ?_
    rintro w ⟨z, ⟨hz, hz'⟩, hzw⟩
    have hj : ∀ j ≤ k, dyadicAverage2D j f w = dyadicAverage2D j f z := fun j hj =>
      dyadicAverage2D_congr f (dyadicIndex2D_eq_of_le hj hzw.symm)
    refine ⟨by rw [hj k le_rfl]; exact hz, fun j hjm => ?_⟩
    rw [hj j (Finset.mem_Ico.1 hjm).2.le]
    exact hz' j hjm
  have hmeas : ∀ k, MeasurableSet (S k) := fun k => by
    rw [hSe k]; exact measurable_dyadicIndex2D k MeasurableSet.of_discrete
  rw [hU, measure_biUnion_finset hd (fun k _ => hmeas k),
    lintegral_biUnion_finset hd (fun k _ => hmeas k), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [hSe k]
  refine mul_volume_preimage_dyadic2D_le ?_
  rintro m ⟨z, ⟨hz, -⟩, rfl⟩
  exact hz

private theorem dyadicMaximal2D_weak_one_one (f : ℂ → ℂ) (c : ℝ≥0∞) :
    c * volume {z : ℂ | c < dyadicMaximal2D f z} ≤ ∫⁻ w, ‖f w‖ₑ := by
  set W : ℕ → Set ℂ := fun N =>
    {z : ℂ | ∃ k ∈ Finset.Icc (-(N : ℤ)) N, c < dyadicAverage2D k f z} with hW
  have hU : {z : ℂ | c < dyadicMaximal2D f z} = ⋃ N : ℕ, W N := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, hW, dyadicMaximal2D, lt_iSup_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k.natAbs, k, Finset.mem_Icc.2 ⟨by omega, by omega⟩, hk⟩
    · rintro ⟨N, k, -, hk⟩; exact ⟨k, hk⟩
  have hmono : Monotone W := by
    intro N N' hNN' z ⟨k, hk, hc⟩
    have := Finset.mem_Icc.1 hk
    exact ⟨k, Finset.mem_Icc.2 ⟨by omega, by omega⟩, hc⟩
  rw [hU, hmono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun N => (mul_volume_window2D_le f c (-(N : ℤ)) N).trans ?_
  exact setLIntegral_le_lintegral _ _

private lemma eNorm_le_dyadicMaximal2D_of_continuous {φ : ℂ → ℂ} (hφ : Continuous φ) (z : ℂ) :
    ‖φ z‖ₑ ≤ dyadicMaximal2D φ z := by
  have heq_eNorm : ∀ u : ℂ, ‖u‖ₑ = ENNReal.ofReal ‖u‖ := fun u => by
    rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg u)]
  have hreal : ∀ ε : ℝ, 0 < ε → ENNReal.ofReal (‖φ z‖ - ε) ≤ dyadicMaximal2D φ z := by
    intro ε hε
    have hcont : ContinuousAt (fun w => ‖φ w‖) z := hφ.norm.continuousAt
    obtain ⟨δ, hδ, hδball⟩ := Metric.continuousAt_iff.1 hcont ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (1 / 2 : ℝ) < 1)
    have hQsub : ∀ w ∈ dyadicSquare (N : ℤ) (dyadicIndex2D (N : ℤ) z),
        ‖φ z‖ - ε ≤ ‖φ w‖ := by
      intro w hw
      have hz : z ∈ dyadicSquare (N : ℤ) (dyadicIndex2D (N : ℤ) z) := mem_dyadicSquare_iff.2 rfl
      have hdist : dist w z < δ := by
        rw [dist_eq_norm]
        have h1 := norm_sub_le_of_mem_dyadicSquare hz hw
        have h2 : ((2 : ℝ) ^ (N : ℤ))⁻¹ = (1 / 2 : ℝ) ^ N := by
          rw [zpow_natCast, one_div, inv_pow]
        linarith
      have hlt := hδball hdist
      rw [Real.dist_eq, abs_sub_lt_iff] at hlt
      linarith
    have havg : ENNReal.ofReal (‖φ z‖ - ε) ≤ dyadicAverage2D (N : ℤ) φ z := by
      rw [dyadicAverage2D, setLAverage_eq,
        ENNReal.le_div_iff_mul_le (Or.inl (volume_dyadicSquare_pos _ _).ne')
          (Or.inl (volume_dyadicSquare_ne_top _ _))]
      calc ENNReal.ofReal (‖φ z‖ - ε) * volume (dyadicSquare (N : ℤ) (dyadicIndex2D (N : ℤ) z))
          = ∫⁻ _ in dyadicSquare (N : ℤ) (dyadicIndex2D (N : ℤ) z),
              ENNReal.ofReal (‖φ z‖ - ε) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ w in dyadicSquare (N : ℤ) (dyadicIndex2D (N : ℤ) z), ‖φ w‖ₑ := by
            refine setLIntegral_mono' (measurableSet_dyadicSquare _ _) fun w hw => ?_
            rw [heq_eNorm]
            exact ENNReal.ofReal_le_ofReal (hQsub w hw)
    exact havg.trans (le_iSup (fun k => dyadicAverage2D k φ z) (N : ℤ))
  have htend0 : Tendsto (fun n : ℕ => ‖φ z‖ - 1 / ((n : ℝ) + 1)) atTop (𝓝 ‖φ z‖) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub h1
  have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (‖φ z‖ - 1 / ((n : ℝ) + 1)))
      atTop (𝓝 (ENNReal.ofReal ‖φ z‖)) :=
    (ENNReal.continuous_ofReal.tendsto _).comp htend0
  rw [heq_eNorm]
  exact le_of_tendsto' htend fun n => hreal (1 / ((n : ℝ) + 1)) (by positivity)

private theorem ae_eNorm_le_dyadicMaximal2D {f : ℂ → ℂ} (hf : Integrable f volume) :
    ∀ᵐ z, ‖f z‖ₑ ≤ dyadicMaximal2D f z := by
  have hf1 : MemLp f 1 volume := memLp_one_iff_integrable.2 hf
  obtain ⟨φ, hφ_lim⟩ := exists_schwartz_tendsto_Lp (p := 1) (by norm_num) (hf1.toLp f)
  have hφ_L1 : Tendsto (fun n => ∫⁻ w, ‖f w - (φ n) w‖ₑ) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => eLpNorm (f - ⇑(φ n)) 1 volume) atTop (𝓝 0) := by
      have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim
      rw [ENNReal.tendsto_nhds_zero]
      intro η hη
      have ⟨δ, hδ, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ η := by
        rcases eq_or_ne η ∞ with rfl | hfin
        · exact ⟨1, one_pos, le_top⟩
        · refine ⟨η.toReal / 2, half_pos (ENNReal.toReal_pos hη.ne' hfin), ?_⟩
          rw [ENNReal.ofReal_le_iff_le_toReal hfin]
          linarith [ENNReal.toReal_pos hη.ne' hfin]
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h1 δ hδ
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      have hdist : ‖(φ n).toLp 1 volume - hf1.toLp f‖ < δ := by
        simpa [Real.dist_eq] using hN n hn
      have hcongr : eLpNorm (f - ⇑(φ n)) 1 volume =
          ENNReal.ofReal ‖(φ n).toLp 1 volume - hf1.toLp f‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
        have hneg : eLpNorm (f - ⇑(φ n)) 1 volume = eLpNorm (⇑(φ n) - f) 1 volume := by
          rw [← eLpNorm_neg (f - ⇑(φ n)), neg_sub]
        rw [hneg]
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((φ n).toLp 1 volume) (hf1.toLp f),
          SchwartzMap.coeFn_toLp (φ n) 1 volume, hf1.coeFn_toLp] with z hsub h1 h2
        simp only [Pi.sub_apply] at hsub ⊢
        rw [hsub, h1, h2]
      rw [hcongr]
      exact (ENNReal.ofReal_le_ofReal hdist.le).trans hδ_le
    refine ht.congr fun n => ?_
    have hsub_int : Integrable (f - ⇑(φ n)) volume := hf.sub (φ n).integrable
    exact eLpNorm_one_eq_lintegral_eNorm (f := f - ⇑(φ n)) hsub_int.aestronglyMeasurable
  have hzero : ∀ m : ℕ,
      volume {z : ℂ | dyadicMaximal2D f z + ENNReal.ofReal (1 / ((m : ℝ) + 1)) < ‖f z‖ₑ} = 0 := by
    intro m
    set η : ℝ≥0∞ := ENNReal.ofReal (1 / ((m : ℝ) + 1))
    set η2 : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * ((m : ℝ) + 1)))
    have hη2_pos : η2 ≠ 0 := by
      simp only [η2, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hη_eq : η = η2 + η2 := by
      simp only [η, η2]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; field_simp; ring
    have hbound : ∀ n : ℕ,
        volume {z : ℂ | dyadicMaximal2D f z + η < ‖f z‖ₑ} ≤
          2 * η2⁻¹ * ∫⁻ w, ‖f w - (φ n) w‖ₑ := by
      intro n
      have hsub : {z : ℂ | dyadicMaximal2D f z + η < ‖f z‖ₑ} ⊆
          {z : ℂ | η2 < ‖f z - (φ n) z‖ₑ} ∪
            {z : ℂ | η2 < dyadicMaximal2D (f - ⇑(φ n)) z} := by
        intro z hz
        simp only [mem_ofPred_eq, mem_union] at hz ⊢
        by_contra h
        push Not at h
        have h1 : ‖f z‖ₑ ≤ ‖f z - (φ n) z‖ₑ + ‖(φ n) z‖ₑ := by
          simpa [sub_add_cancel] using eNorm_add_le (f z - (φ n) z) ((φ n) z)
        have h2 : ‖(φ n) z‖ₑ ≤ dyadicMaximal2D (⇑(φ n)) z :=
          eNorm_le_dyadicMaximal2D_of_continuous (φ n).continuous z
        have h3 : dyadicMaximal2D (⇑(φ n)) z ≤
            dyadicMaximal2D (f - ⇑(φ n)) z + dyadicMaximal2D f z := by
          have hneg : dyadicMaximal2D (-(f - ⇑(φ n))) z = dyadicMaximal2D (f - ⇑(φ n)) z := by
            simp only [dyadicMaximal2D, dyadicAverage2D]
            congr 1; ext k; congr 2; ext w
            simp only [Pi.neg_apply, Pi.sub_apply]
            rw [eNorm_neg]
          have hfm : AEMeasurable (fun w => ‖(-(f - ⇑(φ n))) w‖ₑ) volume :=
            (hf.sub (φ n).integrable).neg.aestronglyMeasurable.eNorm
          calc dyadicMaximal2D (⇑(φ n)) z
              = dyadicMaximal2D (-(f - ⇑(φ n)) + f) z := by
                simp only [dyadicMaximal2D, dyadicAverage2D]
                congr 1; ext k; congr 2; ext w
                simp only [Pi.add_apply, Pi.sub_apply, neg_sub, sub_add_cancel]
            _ ≤ dyadicMaximal2D (-(f - ⇑(φ n))) z + dyadicMaximal2D f z :=
                dyadicMaximal2D_add_le hfm z
            _ = dyadicMaximal2D (f - ⇑(φ n)) z + dyadicMaximal2D f z := by rw [hneg]
        have htot : ‖f z‖ₑ ≤ dyadicMaximal2D f z + η := by
          calc ‖f z‖ₑ ≤ ‖f z - (φ n) z‖ₑ + (dyadicMaximal2D (f - ⇑(φ n)) z +
                dyadicMaximal2D f z) := h1.trans (add_le_add le_rfl (h2.trans h3))
            _ = dyadicMaximal2D f z + (‖f z - (φ n) z‖ₑ + dyadicMaximal2D (f - ⇑(φ n)) z) := by
                ring
            _ ≤ dyadicMaximal2D f z + (η2 + η2) := add_le_add le_rfl (add_le_add h.1 h.2)
            _ = dyadicMaximal2D f z + η := by rw [hη_eq]
        exact (hz.trans_le htot).false
      have hm1 : volume {z : ℂ | η2 < ‖f z - (φ n) z‖ₑ} ≤
          η2⁻¹ * ∫⁻ w, ‖f w - (φ n) w‖ₑ := by
        have hle : η2 * volume {z : ℂ | η2 < ‖f z - (φ n) z‖ₑ} ≤
            ∫⁻ w, ‖f w - (φ n) w‖ₑ := by
          have hge := mul_meas_ge_le_lintegral₀ (hf.sub (φ n).integrable).aestronglyMeasurable.eNorm
            η2
          have hsub' : {z : ℂ | η2 < ‖f z - (φ n) z‖ₑ} ⊆ {z : ℂ | η2 ≤ ‖(f - ⇑(φ n)) z‖ₑ} :=
            fun z hz => show η2 ≤ ‖f z - (φ n) z‖ₑ from le_of_lt hz
          exact (mul_le_mul_of_nonneg_left (measure_mono hsub') zero_le).trans hge
        calc volume {z : ℂ | η2 < ‖f z - (φ n) z‖ₑ}
            = η2⁻¹ * (η2 * volume {z : ℂ | η2 < ‖f z - (φ n) z‖ₑ}) :=
              (ENNReal.inv_mul_cancel_left hη2_pos ENNReal.ofReal_ne_top).symm
          _ ≤ η2⁻¹ * ∫⁻ w, ‖f w - (φ n) w‖ₑ := mul_le_mul_of_nonneg_left hle zero_le
      have hm2 : volume {z : ℂ | η2 < dyadicMaximal2D (f - ⇑(φ n)) z} ≤
          η2⁻¹ * ∫⁻ w, ‖f w - (φ n) w‖ₑ := by
        calc volume {z : ℂ | η2 < dyadicMaximal2D (f - ⇑(φ n)) z}
            = η2⁻¹ * (η2 * volume {z : ℂ | η2 < dyadicMaximal2D (f - ⇑(φ n)) z}) :=
              (ENNReal.inv_mul_cancel_left hη2_pos ENNReal.ofReal_ne_top).symm
          _ ≤ η2⁻¹ * ∫⁻ w, ‖f w - (φ n) w‖ₑ :=
              mul_le_mul_of_nonneg_left (dyadicMaximal2D_weak_one_one (f - ⇑(φ n)) η2) zero_le
      calc volume {z : ℂ | dyadicMaximal2D f z + η < ‖f z‖ₑ}
          ≤ volume {z : ℂ | η2 < ‖f z - (φ n) z‖ₑ} +
              volume {z : ℂ | η2 < dyadicMaximal2D (f - ⇑(φ n)) z} :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ η2⁻¹ * (∫⁻ w, ‖f w - (φ n) w‖ₑ) + η2⁻¹ * ∫⁻ w, ‖f w - (φ n) w‖ₑ :=
            add_le_add hm1 hm2
        _ = 2 * η2⁻¹ * ∫⁻ w, ‖f w - (φ n) w‖ₑ := by ring
    have htend : Tendsto (fun n => 2 * η2⁻¹ * ∫⁻ w, ‖f w - (φ n) w‖ₑ) atTop (𝓝 0) := by
      have hne : 2 * η2⁻¹ ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.inv_ne_top.2 hη2_pos)
      simpa using (ENNReal.Tendsto.const_mul hφ_L1 (Or.inr hne))
    exact le_antisymm (ge_of_tendsto' htend hbound) zero_le
  rw [ae_iff]
  have hsub : {z : ℂ | ¬ ‖f z‖ₑ ≤ dyadicMaximal2D f z} ⊆
      ⋃ m : ℕ, {z : ℂ | dyadicMaximal2D f z + ENNReal.ofReal (1 / ((m : ℝ) + 1)) < ‖f z‖ₑ} := by
    intro z hz
    simp only [mem_ofPred_eq, not_le, mem_iUnion] at hz ⊢
    have hMfin : dyadicMaximal2D f z ≠ ∞ := ne_top_of_lt hz
    have hdiff : 0 < ‖f z‖ₑ - dyadicMaximal2D f z := tsub_pos_of_lt hz
    rcases eq_or_ne ‖f z‖ₑ ∞ with htop | hfin
    · refine ⟨0, ?_⟩
      rw [htop]
      exact ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hMfin, ENNReal.ofReal_lt_top⟩
    · have hreal : 0 < (‖f z‖ₑ - dyadicMaximal2D f z).toReal :=
        ENNReal.toReal_pos hdiff.ne' (ENNReal.sub_ne_top hfin)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hreal
      refine ⟨m, ?_⟩
      have hlt : ENNReal.ofReal (1 / ((m : ℝ) + 1)) < ‖f z‖ₑ - dyadicMaximal2D f z := by
        rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (ENNReal.sub_ne_top hfin)]
        exact hm
      exact lt_tsub_iff_left.1 hlt
  exact measure_mono_null hsub (measure_iUnion_null hzero)

private def IsStoppingLevel2D (f : ℂ → ℂ) (c : ℝ≥0∞) (z : ℂ) (k : ℤ) : Prop :=
  c < dyadicAverage2D k f z ∧ ∀ j < k, dyadicAverage2D j f z ≤ c

private lemma IsStoppingLevel2D.unique {f : ℂ → ℂ} {c : ℝ≥0∞} {z : ℂ} {k k' : ℤ}
    (h : IsStoppingLevel2D f c z k) (h' : IsStoppingLevel2D f c z k') : k = k' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd (h'.2 k hlt) (not_le.2 h.1)
  · exact absurd (h.2 k' hlt) (not_le.2 h'.1)

private lemma IsStoppingLevel2D.of_mem {f : ℂ → ℂ} {c : ℝ≥0∞} {z w : ℂ} {k : ℤ}
    (h : IsStoppingLevel2D f c z k) (hw : w ∈ dyadicSquare k (dyadicIndex2D k z)) :
    IsStoppingLevel2D f c w k := by
  rw [mem_dyadicSquare_iff] at hw
  have hj : ∀ j ≤ k, dyadicAverage2D j f w = dyadicAverage2D j f z := fun j hj =>
    dyadicAverage2D_congr f (dyadicIndex2D_eq_of_le hj hw)
  exact ⟨by rw [hj k le_rfl]; exact h.1, fun j hjk => by rw [hj j hjk.le]; exact h.2 j hjk⟩

private lemma IsStoppingLevel2D.lt_dyadicMaximal2D {f : ℂ → ℂ} {c : ℝ≥0∞} {z : ℂ} {k : ℤ}
    (h : IsStoppingLevel2D f c z k) : c < dyadicMaximal2D f z :=
  h.1.trans_le (le_iSup (fun j : ℤ => dyadicAverage2D j f z) k)

private lemma dyadicAverage2D_le_four_mul_parent (k : ℤ) (f : ℂ → ℂ) (z : ℂ) :
    dyadicAverage2D k f z ≤ 4 * dyadicAverage2D (k - 1) f z := by
  simp only [dyadicAverage2D, setLAverage_eq]
  have hsub := dyadicSquare_subset_parent k z
  have hv : volume (dyadicSquare (k - 1) (dyadicIndex2D (k - 1) z)) =
      4 * volume (dyadicSquare k (dyadicIndex2D k z)) := by
    rw [volume_dyadicSquare, volume_dyadicSquare, ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num), zpow_sub₀ two_ne_zero, zpow_one]
    congr 1; field_simp; ring
  rw [hv, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ (by norm_num) ENNReal.ofNat_ne_top]
  exact ENNReal.div_le_div_right (lintegral_mono_set hsub) _

private lemma IsStoppingLevel2D.dyadicAverage2D_le_four_mul {f : ℂ → ℂ} {c : ℝ≥0∞} {z : ℂ}
    {k : ℤ} (h : IsStoppingLevel2D f c z k) : dyadicAverage2D k f z ≤ 4 * c :=
  (dyadicAverage2D_le_four_mul_parent k f z).trans (by gcongr; exact h.2 (k - 1) (by omega))

private lemma IsStoppingLevel2D.eq_or_disjoint {f : ℂ → ℂ} {c : ℝ≥0∞} {z w : ℂ} {k k' : ℤ}
    (hz : IsStoppingLevel2D f c z k) (hw : IsStoppingLevel2D f c w k') :
    dyadicSquare k (dyadicIndex2D k z) = dyadicSquare k' (dyadicIndex2D k' w) ∨
      Disjoint (dyadicSquare k (dyadicIndex2D k z)) (dyadicSquare k' (dyadicIndex2D k' w)) := by
  by_cases hd : Disjoint (dyadicSquare k (dyadicIndex2D k z))
      (dyadicSquare k' (dyadicIndex2D k' w))
  · exact Or.inr hd
  · left
    obtain ⟨u, huz, huw⟩ := Set.not_disjoint_iff.1 hd
    have hkk : k = k' := (hz.of_mem huz).unique (hw.of_mem huw)
    subst hkk
    rw [mem_dyadicSquare_iff] at huz huw
    rw [← huz, huw]

private lemma exists_isStoppingLevel2D {f : ℂ → ℂ} {c : ℝ≥0∞} (hf : ∫⁻ w, ‖f w‖ₑ ≠ ∞)
    (hc : c ≠ 0) {z : ℂ} (hz : c < dyadicMaximal2D f z) :
    ∃ k, IsStoppingLevel2D f c z k := by
  classical
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((∫⁻ w, ‖f w‖ₑ) / c).toReal
    (by norm_num : (1 : ℝ) < 2)
  have hbdd : ∀ k, c < dyadicAverage2D k f z → -(n : ℤ) ≤ k := by
    intro k hk
    by_contra hlt
    push Not at hlt
    have havg : dyadicAverage2D k f z ≤ (∫⁻ w, ‖f w‖ₑ) / ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹ ^ 2) := by
      rw [dyadicAverage2D, setLAverage_eq, volume_dyadicSquare]
      exact ENNReal.div_le_div_right (setLIntegral_le_lintegral _ _) _
    have h1 := hk.trans_le havg
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ ^ 2 := pow_pos (inv_pos.2 (zpow_pos two_pos k)) 2
    have hv0 : ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 hpos).ne'
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hv0) (Or.inl ENNReal.ofReal_ne_top), mul_comm,
      ← ENNReal.lt_div_iff_mul_lt (Or.inl hc) (Or.inr hv0)] at h1
    rw [ENNReal.ofReal_lt_iff_lt_toReal hpos.le (ENNReal.div_ne_top hf hc)] at h1
    have h2 : (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ k)⁻¹ ^ 2 := by
      have hge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ := by
        rw [← zpow_neg]
        exact one_le_zpow₀ (by norm_num) (by omega)
      have hpow : (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ k)⁻¹ := by
        rw [← zpow_neg, ← zpow_natCast]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      nlinarith
    linarith
  have hne : ∃ k, c < dyadicAverage2D k f z := by
    simpa [dyadicMaximal2D, lt_iSup_iff] using hz
  obtain ⟨k, hk, hmin⟩ := Int.exists_least_of_bdd ⟨-(n : ℤ), hbdd⟩ hne
  refine ⟨k, hk, fun j hj => ?_⟩
  by_contra hlt
  exact absurd (hmin j (not_le.1 hlt)) (not_le.2 hj)

/-! ### Section 4: CZ weak-(1,1), Marcinkiewicz interpolation, duality, and Cotlar's inequality -/

private lemma eNorm_eq_ofReal_norm (z : ℂ) : ‖z‖ₑ = ENNReal.ofReal ‖z‖ := by
  rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg z)]

private lemma eNorm_setAverage_le_setLAverage {s : Set ℂ} {f : ℂ → ℂ}
    (hs0 : volume s ≠ 0) (hst : volume s ≠ ∞) :
    ‖⨍ w in s, f w‖ₑ ≤ ⨍⁻ w in s, ‖f w‖ₑ ∂volume := by
  rw [setAverage_eq, setLAverage_eq, Measure.real_def, eNorm_eq_ofReal_norm, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul (inv_nonneg.2 ENNReal.toReal_nonneg),
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hs0 hst), ENNReal.ofReal_toReal hst,
    ← eNorm_eq_ofReal_norm, ENNReal.div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (eNorm_integral_le_lintegral_eNorm _) zero_le

private lemma coeFn_finset_sum_Lp {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (s : Finset ι) (f : ι → Lp (α := ℂ) ℂ p volume) :
    ((∑ i ∈ s, f i : Lp (α := ℂ) ℂ p volume) : ℂ → ℂ) =ᵐ[volume]
      fun z => ∑ i ∈ s, (f i : ℂ → ℂ) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ p volume] with z hz
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with z hadd hih
    simp only [Pi.add_apply] at hadd
    rw [hadd, hih, Finset.sum_insert ha]

private theorem lintegral_beurlingL2_bad_piece_le {k : ℤ} {m : ℤ × ℤ} {b : ℂ → ℂ}
    (hb1 : Integrable b volume) (hb2 : MemLp b 2 volume)
    (hsupp : ∀ w ∉ dyadicSquare k m, b w = 0) (hzero : ∫ w, b w = 0) :
    ∫⁻ z in (Metric.closedBall (dyadicCenter k m) (2 * ((2 : ℝ) ^ k)⁻¹))ᶜ,
        ‖(beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ ≤ 10 * ∫⁻ w, ‖b w‖ₑ := by
  set ℓ : ℝ := ((2 : ℝ) ^ k)⁻¹ with hℓdef
  have hℓ : 0 < ℓ := inv_pos.2 (zpow_pos two_pos k)
  set c₀ : ℂ := dyadicCenter k m with hc₀
  set s : Set ℂ := (Metric.closedBall c₀ (2 * ℓ))ᶜ with hsdef
  have hs_meas : MeasurableSet s := Metric.isClosed_closedBall.measurableSet.compl
  have hs_eq : s = {z : ℂ | 2 * ℓ < ‖z - c₀‖} := by
    ext z; simp [hsdef, Metric.mem_closedBall, dist_eq_norm]
  have hvanish : ∀ z ∈ s, ∀ w : ℂ, ‖w - z‖ ≤ ℓ / 2 → b w = 0 := by
    intro z hz w hwz
    refine hsupp w fun hwQ => ?_
    rw [hs_eq, mem_ofPred_eq] at hz
    have hwc : ‖w - c₀‖ ≤ ℓ := norm_sub_dyadicCenter_le hwQ
    have htri : ‖z - c₀‖ ≤ ‖w - z‖ + ‖w - c₀‖ := by
      calc ‖z - c₀‖ = ‖(z - w) + (w - c₀)‖ := by ring_nf
        _ ≤ ‖z - w‖ + ‖w - c₀‖ := norm_add_le _ _
        _ = ‖w - z‖ + ‖w - c₀‖ := by rw [norm_sub_rev]
    linarith
  have hae := beurlingL2_ae_eq_beurlingTrunc_on_disjoint hb2 hs_meas (half_pos hℓ) hvanish
  rw [lintegral_congr_ae (hae.mono fun z hz => by rw [hz])]
  have hpt : ∀ z ∈ s, ‖beurlingTrunc (ℓ / 2) b z‖ₑ ≤
      ENNReal.ofReal ((10 / Real.pi) * ℓ) * ENNReal.ofReal (‖z - c₀‖ ^ (-3 : ℝ)) *
        ∫⁻ w, ‖b w‖ₑ := by
    intro z hz
    have hz_gt : 2 * ℓ < ‖z - c₀‖ := by rwa [hs_eq] at hz
    have hzc_pos : 0 < ‖z - c₀‖ := by linarith
    have hzc_ne : z - c₀ ≠ 0 := norm_ne_zero_iff.1 hzc_pos.ne'
    have hQ_int : ∫ w in dyadicSquare k m, b w = 0 := by
      rw [← hzero, ← integral_indicator (measurableSet_dyadicSquare k m)]
      congr 1; ext w
      by_cases hw : w ∈ dyadicSquare k m
      · rw [indicator_of_mem hw]
      · rw [indicator_of_notMem hw, hsupp w hw]
    have htrunc_eq : beurlingTrunc (ℓ / 2) b z =
        -(1 / (Real.pi : ℂ)) *
          ∫ w in dyadicSquare k m, b w * (1 / (z - w) ^ 2 - 1 / (z - c₀) ^ 2) := by
      have h1 : ∫ w in {w : ℂ | ℓ / 2 < ‖w - z‖}, b w / (z - w) ^ 2 =
          ∫ w in dyadicSquare k m, b w / (z - w) ^ 2 := by
        rw [← integral_indicator (measurableSet_gt_norm_sub z (ℓ / 2)),
          ← integral_indicator (measurableSet_dyadicSquare k m)]
        congr 1; ext w
        by_cases hwQ : w ∈ dyadicSquare k m
        · have hgt : ℓ / 2 < ‖w - z‖ := by
            by_contra hle; push Not at hle
            have hwc := norm_sub_dyadicCenter_le hwQ
            have htri : ‖z - c₀‖ ≤ ‖w - z‖ + ‖w - c₀‖ := by
              calc ‖z - c₀‖ = ‖(z - w) + (w - c₀)‖ := by ring_nf
                _ ≤ ‖z - w‖ + ‖w - c₀‖ := norm_add_le _ _
                _ = ‖w - z‖ + ‖w - c₀‖ := by rw [norm_sub_rev]
            linarith
          rw [indicator_of_mem (show w ∈ {w : ℂ | ℓ / 2 < ‖w - z‖} from hgt),
            indicator_of_mem hwQ]
        · by_cases hgt : ℓ / 2 < ‖w - z‖
          · rw [indicator_of_mem (show w ∈ {w : ℂ | ℓ / 2 < ‖w - z‖} from hgt),
              indicator_of_notMem hwQ, hsupp w hwQ, zero_div]
          · rw [indicator_of_notMem (show w ∉ {w : ℂ | ℓ / 2 < ‖w - z‖} from hgt),
              indicator_of_notMem hwQ]
      have h2 : ∫ w in dyadicSquare k m, b w / (z - c₀) ^ 2 = 0 := by
        simp_rw [div_eq_mul_inv]
        rw [integral_mul_const, hQ_int, zero_mul]
      have hint1 : IntegrableOn (fun w : ℂ => b w / (z - w) ^ 2) (dyadicSquare k m) volume := by
        have hdom : IntegrableOn (fun w : ℂ => (ℓ / 2) ^ (-2 : ℝ) * ‖b w‖)
            (dyadicSquare k m) volume := (hb1.norm.integrableOn).const_mul _
        refine hdom.mono' ?_ ?_
        · have hrew : (fun w : ℂ => b w / (z - w) ^ 2) = fun w => b w * ((z - w) ^ 2)⁻¹ := by
            ext w; rw [div_eq_mul_inv]
          rw [hrew]
          exact hb1.aestronglyMeasurable.restrict.mul
            (((continuous_const.sub continuous_id).pow 2).measurable.inv.aestronglyMeasurable)
        · filter_upwards [ae_restrict_mem (measurableSet_dyadicSquare k m)] with w hwQ
          have hwc := norm_sub_dyadicCenter_le hwQ
          have hzw : ℓ / 2 ≤ ‖z - w‖ := by
            have htri : ‖z - c₀‖ ≤ ‖z - w‖ + ‖w - c₀‖ := by
              calc ‖z - c₀‖ = ‖(z - w) + (w - c₀)‖ := by ring_nf
                _ ≤ ‖z - w‖ + ‖w - c₀‖ := norm_add_le _ _
            linarith
          rw [norm_div, norm_pow, div_eq_mul_inv, mul_comm, Real.rpow_neg (by positivity),
            Real.rpow_two]
          exact mul_le_mul_of_nonneg_right
            (inv_anti₀ (pow_pos (half_pos hℓ) 2) (pow_le_pow_left₀ (half_pos hℓ).le hzw 2))
            (norm_nonneg _)
      have hint2 : IntegrableOn (fun w : ℂ => b w / (z - c₀) ^ 2) (dyadicSquare k m) volume := by
        simp_rw [div_eq_mul_inv]; exact hb1.integrableOn.mul_const _
      rw [beurlingTrunc, h1, ← sub_zero (∫ w in dyadicSquare k m, b w / (z - w) ^ 2), ← h2,
        ← integral_sub hint1 hint2]
      congr 1
      refine setIntegral_congr_fun (measurableSet_dyadicSquare k m) fun w _ => by ring
    have hker : ∀ w ∈ dyadicSquare k m,
        ‖1 / (z - w) ^ 2 - 1 / (z - c₀) ^ 2‖ ≤ 10 * ℓ * ‖z - c₀‖ ^ (-3 : ℝ) := by
      intro w hwQ
      have hwc : ‖w - c₀‖ ≤ ℓ := norm_sub_dyadicCenter_le hwQ
      have hzw_lo : ‖z - c₀‖ / 2 ≤ ‖z - w‖ := by
        have htri : ‖z - c₀‖ ≤ ‖z - w‖ + ‖w - c₀‖ := by
          calc ‖z - c₀‖ = ‖(z - w) + (w - c₀)‖ := by ring_nf
            _ ≤ ‖z - w‖ + ‖w - c₀‖ := norm_add_le _ _
        linarith
      have hzw_hi : ‖z - w‖ ≤ 3 / 2 * ‖z - c₀‖ := by
        have htri : ‖z - w‖ ≤ ‖z - c₀‖ + ‖w - c₀‖ := by
          calc ‖z - w‖ = ‖(z - c₀) - (w - c₀)‖ := by ring_nf
            _ ≤ ‖z - c₀‖ + ‖w - c₀‖ := norm_sub_le _ _
        linarith
      have hzw_ne : z - w ≠ 0 := norm_ne_zero_iff.1 (by linarith)
      have halg : 1 / (z - w) ^ 2 - 1 / (z - c₀) ^ 2 =
          (w - c₀) * ((z - c₀) + (z - w)) / ((z - w) ^ 2 * (z - c₀) ^ 2) := by
        field_simp; ring
      rw [halg, norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
      have hnum : ‖w - c₀‖ * ‖(z - c₀) + (z - w)‖ ≤ ℓ * (5 / 2 * ‖z - c₀‖) := by
        refine mul_le_mul hwc ?_ (norm_nonneg _) hℓ.le
        exact (norm_add_le _ _).trans (by linarith)
      have hden : (‖z - c₀‖ / 2) ^ 2 * ‖z - c₀‖ ^ 2 ≤ ‖z - w‖ ^ 2 * ‖z - c₀‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hzw_lo 2) (sq_nonneg _)
      have hden_pos : 0 < (‖z - c₀‖ / 2) ^ 2 * ‖z - c₀‖ ^ 2 := by positivity
      calc ‖w - c₀‖ * ‖(z - c₀) + (z - w)‖ / (‖z - w‖ ^ 2 * ‖z - c₀‖ ^ 2)
          ≤ (ℓ * (5 / 2 * ‖z - c₀‖)) / ((‖z - c₀‖ / 2) ^ 2 * ‖z - c₀‖ ^ 2) :=
            div_le_div₀ (by positivity) hnum hden_pos hden
        _ = 10 * ℓ * ‖z - c₀‖ ^ (-3 : ℝ) := by
            rw [Real.rpow_neg hzc_pos.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
            have hne : ‖z - c₀‖ ≠ 0 := hzc_pos.ne'
            field_simp; ring
    have hnorm : ‖beurlingTrunc (ℓ / 2) b z‖ ≤
        (10 / Real.pi) * ℓ * ‖z - c₀‖ ^ (-3 : ℝ) * ∫ w, ‖b w‖ := by
      rw [htrunc_eq, norm_mul, norm_neg, one_div, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      have hint_ker : IntegrableOn (fun w => 10 * ℓ * ‖z - c₀‖ ^ (-3 : ℝ) * ‖b w‖)
          (dyadicSquare k m) volume := (hb1.norm.integrableOn).const_mul _
      have hle_int : ‖∫ w in dyadicSquare k m, b w * (1 / (z - w) ^ 2 - 1 / (z - c₀) ^ 2)‖ ≤
          10 * ℓ * ‖z - c₀‖ ^ (-3 : ℝ) * ∫ w in dyadicSquare k m, ‖b w‖ := by
        calc ‖∫ w in dyadicSquare k m, b w * (1 / (z - w) ^ 2 - 1 / (z - c₀) ^ 2)‖
            ≤ ∫ w in dyadicSquare k m, ‖b w * (1 / (z - w) ^ 2 - 1 / (z - c₀) ^ 2)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ w in dyadicSquare k m, 10 * ℓ * ‖z - c₀‖ ^ (-3 : ℝ) * ‖b w‖ := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                hint_ker ?_
              filter_upwards [ae_restrict_mem (measurableSet_dyadicSquare k m)] with w hwQ
              rw [norm_mul, mul_comm ‖b w‖]
              exact mul_le_mul_of_nonneg_right (hker w hwQ) (norm_nonneg _)
          _ = 10 * ℓ * ‖z - c₀‖ ^ (-3 : ℝ) * ∫ w in dyadicSquare k m, ‖b w‖ :=
              integral_const_mul _ _
      have hset_le : ∫ w in dyadicSquare k m, ‖b w‖ ≤ ∫ w, ‖b w‖ :=
        setIntegral_le_integral hb1.norm (Eventually.of_forall fun _ => norm_nonneg _)
      calc Real.pi⁻¹ * ‖∫ w in dyadicSquare k m, b w * (1 / (z - w) ^ 2 - 1 / (z - c₀) ^ 2)‖
          ≤ Real.pi⁻¹ * (10 * ℓ * ‖z - c₀‖ ^ (-3 : ℝ) * ∫ w, ‖b w‖) := by
            refine mul_le_mul_of_nonneg_left (hle_int.trans ?_) (inv_nonneg.2 Real.pi_pos.le)
            exact mul_le_mul_of_nonneg_left hset_le (by positivity)
        _ = (10 / Real.pi) * ℓ * ‖z - c₀‖ ^ (-3 : ℝ) * ∫ w, ‖b w‖ := by ring
    rw [eNorm_eq_ofReal_norm]
    have hL1 : ENNReal.ofReal (∫ w, ‖b w‖) = ∫⁻ w, ‖b w‖ₑ := by
      rw [ofReal_integral_norm_eq_lintegral_eNorm hb1]
    calc ENNReal.ofReal ‖beurlingTrunc (ℓ / 2) b z‖
        ≤ ENNReal.ofReal ((10 / Real.pi) * ℓ * ‖z - c₀‖ ^ (-3 : ℝ) * ∫ w, ‖b w‖) :=
          ENNReal.ofReal_le_ofReal hnorm
      _ = ENNReal.ofReal ((10 / Real.pi) * ℓ) * ENNReal.ofReal (‖z - c₀‖ ^ (-3 : ℝ)) *
            ENNReal.ofReal (∫ w, ‖b w‖) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((10 / Real.pi) * ℓ) * ENNReal.ofReal (‖z - c₀‖ ^ (-3 : ℝ)) *
            ∫⁻ w, ‖b w‖ₑ := by rw [hL1]
  have hshift : ∫⁻ z in s, ENNReal.ofReal (‖z - c₀‖ ^ (-3 : ℝ)) =
      ENNReal.ofReal (Real.pi / ℓ) := by
    rw [hs_eq, ← lintegral_indicator (measurableSet_gt_norm_sub c₀ (2 * ℓ))]
    have hrew : (fun z : ℂ => {z : ℂ | 2 * ℓ < ‖z - c₀‖}.indicator
        (fun z => ENNReal.ofReal (‖z - c₀‖ ^ (-3 : ℝ))) z) =
        fun z => {u : ℂ | 2 * ℓ < ‖u‖}.indicator
          (fun u => ENNReal.ofReal (‖u‖ ^ (-3 : ℝ))) (z - c₀) := by
      ext z; simp [Set.indicator_apply]
    rw [hrew, lintegral_sub_right_eq_self _ c₀, lintegral_indicator (measurableSet_gt_norm (2 * ℓ)),
      lintegral_norm_rpow_Ioi (s := -3) (by norm_num) (by positivity)]
    congr 1
    have h1 : (-3 : ℝ) + 2 = -1 := by norm_num
    rw [h1, Real.rpow_neg_one]
    have hℓ0 : ℓ ≠ 0 := hℓ.ne'
    field_simp
  calc ∫⁻ z in s, ‖beurlingTrunc (ℓ / 2) b z‖ₑ
      ≤ ∫⁻ z in s, ENNReal.ofReal ((10 / Real.pi) * ℓ) * ENNReal.ofReal (‖z - c₀‖ ^ (-3 : ℝ)) *
          ∫⁻ w, ‖b w‖ₑ := setLIntegral_mono' hs_meas hpt
    _ = ENNReal.ofReal ((10 / Real.pi) * ℓ) * (∫⁻ z in s, ENNReal.ofReal (‖z - c₀‖ ^ (-3 : ℝ))) *
          ∫⁻ w, ‖b w‖ₑ := by
        rw [lintegral_mul_const' _ _ hb1.2.ne, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal ((10 / Real.pi) * ℓ) * ENNReal.ofReal (Real.pi / ℓ) * ∫⁻ w, ‖b w‖ₑ := by
        rw [hshift]
    _ = 10 * ∫⁻ w, ‖b w‖ₑ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        have h10 : (10 / Real.pi) * ℓ * (Real.pi / ℓ) = 10 := by
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          have hℓ0 : ℓ ≠ 0 := hℓ.ne'
          field_simp
        rw [h10, ENNReal.ofReal_ofNat]

private theorem beurlingL2_weak_one_one {f : ℂ → ℂ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) (c : ℝ≥0∞) :
    c * volume {z : ℂ | c < ‖(beurlingL2 (hf2.toLp f) : ℂ → ℂ) z‖ₑ} ≤
      72 * ∫⁻ w, ‖f w‖ₑ := by
  classical
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  rcases eq_or_ne c ∞ with rfl | hct
  · have : {z : ℂ | (∞ : ℝ≥0∞) < ‖(beurlingL2 (hf2.toLp f) : ℂ → ℂ) z‖ₑ} = ∅ := by
      ext z; simp
    rw [this]; simp
  set Ω : Set ℂ := {z : ℂ | c < dyadicMaximal2D f z} with hΩdef
  have hΩ_meas : MeasurableSet Ω := measurableSet_lt measurable_const (measurable_dyadicMaximal2D f)
  set S : Set (ℤ × ℤ × ℤ) :=
    {q | ∃ z ∈ dyadicSquare q.1 q.2, IsStoppingLevel2D f c z q.1} with hSdef
  let Q : ℤ × ℤ × ℤ → Set ℂ := fun q => dyadicSquare q.1 q.2
  have hQ_meas : ∀ q : ℤ × ℤ × ℤ, MeasurableSet (Q q) := fun q =>
    measurableSet_dyadicSquare q.1 q.2
  have hQ_vol_pos : ∀ q : ℤ × ℤ × ℤ, 0 < volume (Q q) := fun q =>
    volume_dyadicSquare_pos q.1 q.2
  have hQ_vol_ne_top : ∀ q : ℤ × ℤ × ℤ, volume (Q q) ≠ ∞ := fun q =>
    volume_dyadicSquare_ne_top q.1 q.2
  have hS_stop : ∀ q ∈ S, ∀ z ∈ Q q, IsStoppingLevel2D f c z q.1 := by
    rintro q ⟨z₀, hz₀, hstop⟩ z hz
    have hidx : dyadicIndex2D q.1 z₀ = q.2 := mem_dyadicSquare_iff.1 hz₀
    exact hstop.of_mem (by rwa [hidx])
  have hS_disj : S.PairwiseDisjoint Q := by
    intro q hq q' hq' hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz hz'
    have h1 := hS_stop q hq z hz
    have h2 := hS_stop q' hq' z hz'
    have hk : q.1 = q'.1 := h1.unique h2
    have hm1 : dyadicIndex2D q.1 z = q.2 := mem_dyadicSquare_iff.1 hz
    have hm2 : dyadicIndex2D q'.1 z = q'.2 := mem_dyadicSquare_iff.1 hz'
    exact hne (Prod.ext hk (by rw [← hm1, ← hm2, hk]))
  have hΩ_eq : Ω = ⋃ q ∈ S, Q q := by
    ext z
    simp only [hΩdef, mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hz
      obtain ⟨k, hk⟩ := exists_isStoppingLevel2D hf1.2.ne hc0 hz
      refine ⟨(k, dyadicIndex2D k z), ⟨z, mem_dyadicSquare_iff.2 rfl, hk⟩,
        mem_dyadicSquare_iff.2 rfl⟩
    · rintro ⟨q, hq, hz⟩
      exact (hS_stop q hq z hz).lt_dyadicMaximal2D
  have hS_count : S.Countable := Set.to_countable S
  let avg : ℤ × ℤ × ℤ → ℂ := fun q => ⨍ w in Q q, f w
  have havg_le : ∀ q ∈ S, ‖avg q‖ₑ ≤ 4 * c := by
    rintro q ⟨z₀, hz₀, hstop⟩
    have hidx : dyadicIndex2D q.1 z₀ = q.2 := mem_dyadicSquare_iff.1 hz₀
    calc ‖avg q‖ₑ
        ≤ ⨍⁻ w in Q q, ‖f w‖ₑ ∂volume :=
          eNorm_setAverage_le_setLAverage (volume_dyadicSquare_pos _ _).ne'
            (volume_dyadicSquare_ne_top _ _)
      _ = dyadicAverage2D q.1 f z₀ := by rw [dyadicAverage2D, hidx]
      _ ≤ 4 * c := hstop.dyadicAverage2D_le_four_mul
  let g : ℂ → ℂ := fun z =>
    Ωᶜ.indicator f z + ∑' q : S, (Q q.1).indicator (fun _ => avg q.1) z
  let bPiece : ℤ × ℤ × ℤ → ℂ → ℂ := fun q => (Q q).indicator (fun w => f w - avg q)
  let b : ℂ → ℂ := f - g
  have hg_of_notMem : ∀ z ∉ Ω, g z = f z := by
    intro z hz
    have hzero : ∑' q : S, (Q q.1).indicator (fun _ => avg q.1) z = 0 := by
      have hfn : ∀ q : S, (Q q.1).indicator (fun _ => avg q.1) z = 0 := fun q =>
        indicator_of_notMem (fun hzq => hz (by rw [hΩ_eq]; exact mem_biUnion q.2 hzq)) _
      simp [hfn]
    simp only [g, indicator_of_mem (show z ∈ Ωᶜ from hz), hzero, add_zero]
  have hg_of_mem : ∀ q : S, ∀ z ∈ Q q.1, g z = avg q.1 := by
    intro q z hz
    have hzΩ : z ∈ Ω := by rw [hΩ_eq]; exact mem_biUnion q.2 hz
    have hsum : ∑' q' : S, (Q q'.1).indicator (fun _ => avg q'.1) z = avg q.1 := by
      rw [tsum_eq_single q (fun q' hq' => indicator_of_notMem (fun hz' =>
        Set.disjoint_left.1 (hS_disj q.2 q'.2 (fun h => hq' (Subtype.ext h.symm))) hz hz') _),
        indicator_of_mem hz]
    simp only [g, indicator_of_notMem (show z ∉ Ωᶜ from not_not.2 hzΩ), hsum, zero_add]
  have hb_of_notMem : ∀ z ∉ Ω, b z = 0 := fun z hz => by
    simp only [b, Pi.sub_apply, hg_of_notMem z hz, sub_self]
  have hb_of_mem : ∀ q : S, ∀ z ∈ Q q.1, b z = bPiece q.1 z := fun q z hz => by
    simp only [b, Pi.sub_apply, hg_of_mem q z hz, bPiece, indicator_of_mem hz]
  have : Countable S := hS_count.to_subtype
  let : Encodable S := Encodable.ofCountable S
  let F : ℕ → Finset S := fun N =>
    (Finset.range N).biUnion fun n => (Encodable.decode (α := S) n).toFinset
  have hF_cov : ∀ q : S, ∃ N : ℕ, ∀ n ≥ N, q ∈ F n := fun q =>
    ⟨Encodable.encode q + 1, fun n hn => by
      simp only [F, Finset.mem_biUnion, Finset.mem_range, Option.mem_toFinset]
      exact ⟨Encodable.encode q, by omega, Encodable.encodek q⟩⟩
  have hg_meas : AEStronglyMeasurable g volume := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N z => Ωᶜ.indicator f z + ∑ q ∈ F N, (Q q.1).indicator (fun _ => avg q.1) z)
      (fun N => (hf1.aestronglyMeasurable.indicator hΩ_meas.compl).add
        (Finset.aestronglyMeasurable_fun_sum (F N) fun q _ =>
          aestronglyMeasurable_const.indicator (hQ_meas q.1))) ?_
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ Ω
    · rw [hΩ_eq] at hz
      obtain ⟨q₀, hq₀, hzq₀⟩ := mem_iUnion₂.1 hz
      obtain ⟨N₀, hN₀⟩ := hF_cov ⟨q₀, hq₀⟩
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
      have hsum : ∑ q ∈ F N, (Q q.1).indicator (fun _ => avg q.1) z = avg q₀ := by
        rw [Finset.sum_eq_single ⟨q₀, hq₀⟩
          (fun q' _ hq' => indicator_of_notMem (fun hz' =>
            Set.disjoint_left.1 (hS_disj hq₀ q'.2 (fun h => hq' (Subtype.ext h.symm))) hzq₀ hz') _)
          (fun hnot => absurd (hN₀ N hN) hnot),
          indicator_of_mem hzq₀]
      rw [hg_of_mem ⟨q₀, hq₀⟩ z hzq₀, hsum,
        indicator_of_notMem (show z ∉ Ωᶜ from not_not.2
          (by rw [hΩ_eq]; exact mem_biUnion hq₀ hzq₀)),
        zero_add]
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ => ?_
      have hsum : ∑ q ∈ F N, (Q q.1).indicator (fun _ => avg q.1) z = 0 :=
        Finset.sum_eq_zero fun q _ => indicator_of_notMem (fun hzq =>
          hz (by rw [hΩ_eq]; exact mem_biUnion q.2 hzq)) _
      rw [hg_of_notMem z hz, hsum, add_zero, indicator_of_mem (show z ∈ Ωᶜ from hz)]
  have hg_ae_le : ∀ᵐ z, ‖g z‖ₑ ≤ 4 * c := by
    filter_upwards [ae_eNorm_le_dyadicMaximal2D hf1] with z hz
    by_cases hzΩ : z ∈ Ω
    · rw [hΩ_eq] at hzΩ
      obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hzΩ
      rw [hg_of_mem ⟨q, hq⟩ z hzq]
      exact havg_le q hq
    · rw [hg_of_notMem z hzΩ]
      have hle : dyadicMaximal2D f z ≤ c := not_lt.1 hzΩ
      calc ‖f z‖ₑ ≤ dyadicMaximal2D f z := hz
        _ ≤ c := hle
        _ = 1 * c := (one_mul c).symm
        _ ≤ 4 * c := mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have hg_L1 : ∫⁻ z, ‖g z‖ₑ ≤ ∫⁻ z, ‖f z‖ₑ := by
    rw [← lintegral_add_compl (fun z => ‖g z‖ₑ) hΩ_meas,
      ← lintegral_add_compl (fun z => ‖f z‖ₑ) hΩ_meas]
    refine add_le_add ?_ ?_
    · rw [hΩ_eq, lintegral_biUnion hS_count (fun q _ => measurableSet_dyadicSquare _ _) hS_disj,
        lintegral_biUnion hS_count (fun q _ => measurableSet_dyadicSquare _ _) hS_disj]
      refine tsum_le_tsum fun q => ?_
      have hcongr : ∫⁻ z in Q q.1, ‖g z‖ₑ = ∫⁻ _ in Q q.1, ‖avg q.1‖ₑ :=
        setLIntegral_congr_fun (measurableSet_dyadicSquare _ _) fun z hz => by
          rw [hg_of_mem q z hz]
      rw [hcongr, setLIntegral_const]
      have hle := eNorm_setAverage_le_setLAverage (f := f)
        (volume_dyadicSquare_pos q.1.1 q.1.2).ne' (volume_dyadicSquare_ne_top q.1.1 q.1.2)
      rwa [setLAverage_eq, ENNReal.le_div_iff_mul_le
        (Or.inl (volume_dyadicSquare_pos q.1.1 q.1.2).ne')
        (Or.inl (volume_dyadicSquare_ne_top q.1.1 q.1.2))] at hle
    · refine le_of_eq (setLIntegral_congr_fun hΩ_meas.compl fun z hz => ?_)
      rw [hg_of_notMem z hz]
  have hg_L2_sq : ∫⁻ z, ‖g z‖ₑ ^ 2 ≤ 4 * c * ∫⁻ z, ‖f z‖ₑ := by
    calc ∫⁻ z, ‖g z‖ₑ ^ 2
        ≤ ∫⁻ z, (4 * c) * ‖g z‖ₑ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hg_ae_le] with z hz
          rw [sq]
          exact mul_le_mul_of_nonneg_right hz zero_le
      _ = 4 * c * ∫⁻ z, ‖g z‖ₑ :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hct)
      _ ≤ 4 * c * ∫⁻ z, ‖f z‖ₑ := mul_le_mul_of_nonneg_left hg_L1 zero_le
  have hg2 : MemLp g 2 volume := by
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg_meas]
    simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ne_top_of_le_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hct) hf1.2.ne) hg_L2_sq)
  have hb2 : MemLp b 2 volume := hf2.sub hg2
  have hbPiece_int : ∀ q : S, Integrable (bPiece q.1) volume := fun q => by
    have hconst : IntegrableOn (fun _ : ℂ => avg q.1) (Q q.1) volume :=
      integrableOn_const (C := avg q.1) (hs := hQ_vol_ne_top q.1)
    exact (integrable_indicator_iff (hQ_meas q.1)).2 (hf1.integrableOn.sub hconst)
  have hbPiece_L2 : ∀ q : S, MemLp (bPiece q.1) 2 volume := fun q => by
    have h1 : MemLp ((Q q.1).indicator f) 2 volume :=
      hf2.indicator (hQ_meas q.1).nullMeasurableSet
    have h2 : MemLp ((Q q.1).indicator (fun _ => avg q.1)) 2 volume :=
      memLp_indicator_const 2 (hQ_meas q.1).nullMeasurableSet (avg q.1) (Or.inr (hQ_vol_ne_top q.1))
    have heq : bPiece q.1 = (Q q.1).indicator f - (Q q.1).indicator (fun _ => avg q.1) := by
      ext w; by_cases hw : w ∈ Q q.1 <;> simp [bPiece, hw]
    rw [heq]; exact h1.sub h2
  have hbPiece_zero : ∀ q : S, ∫ w, bPiece q.1 w = 0 := fun q => by
    have hconst : IntegrableOn (fun _ : ℂ => avg q.1) (Q q.1) volume :=
      integrableOn_const (C := avg q.1) (hs := hQ_vol_ne_top q.1)
    dsimp only [bPiece]
    rw [integral_indicator (hQ_meas q.1), integral_sub hf1.integrableOn hconst,
      setIntegral_const]
    dsimp only [avg]
    rw [setAverage_eq, smul_smul, Measure.real_def,
      mul_inv_cancel₀ (ENNReal.toReal_pos (hQ_vol_pos q.1).ne' (hQ_vol_ne_top q.1)).ne',
      one_smul, sub_self]
  have hbPiece_L1 : ∀ q : S, ∫⁻ w, ‖bPiece q.1 w‖ₑ ≤ 2 * ∫⁻ w in Q q.1, ‖f w‖ₑ := fun q => by
    calc ∫⁻ w, ‖bPiece q.1 w‖ₑ
        = ∫⁻ w in Q q.1, ‖f w - avg q.1‖ₑ := by
          rw [← lintegral_indicator (measurableSet_dyadicSquare q.1.1 q.1.2)]
          refine lintegral_congr fun w => ?_
          by_cases hw : w ∈ Q q.1
          · simp only [bPiece, Q, indicator_of_mem hw]
          · simp only [bPiece, Q, indicator_of_notMem hw, eNorm_zero]
      _ ≤ ∫⁻ w in Q q.1, (‖f w‖ₑ + ‖avg q.1‖ₑ) :=
          lintegral_mono fun w => eNorm_sub_le
      _ = (∫⁻ w in Q q.1, ‖f w‖ₑ) + ‖avg q.1‖ₑ * volume (Q q.1) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ (∫⁻ w in Q q.1, ‖f w‖ₑ) + ∫⁻ w in Q q.1, ‖f w‖ₑ := by
          gcongr
          have hle := eNorm_setAverage_le_setLAverage (f := f)
            (volume_dyadicSquare_pos q.1.1 q.1.2).ne' (volume_dyadicSquare_ne_top q.1.1 q.1.2)
          rwa [setLAverage_eq, ENNReal.le_div_iff_mul_le
            (Or.inl (volume_dyadicSquare_pos q.1.1 q.1.2).ne')
            (Or.inl (volume_dyadicSquare_ne_top q.1.1 q.1.2))] at hle
      _ = 2 * ∫⁻ w in Q q.1, ‖f w‖ₑ := by rw [two_mul]
  let bSum : ℕ → Lp (α := ℂ) ℂ 2 volume := fun N =>
    ∑ q ∈ F N, (hbPiece_L2 q).toLp (bPiece q.1)
  have hbSum_tendsto : Tendsto bSum atTop (𝓝 (hb2.toLp b)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hL2_sq : Tendsto (fun N => ∫⁻ z, ‖b z - ∑ q ∈ F N, bPiece q.1 z‖ₑ ^ 2) atTop (𝓝 0) := by
      have hdom : ∫⁻ z, ‖b z‖ₑ ^ 2 ≠ ∞ := by
        have h := hb2.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hb2.aestronglyMeasurable] at h
        simp only [ENNReal.toReal_ofNat, one_div] at h
        intro htop
        have h2 : (∫⁻ z, ‖b z‖ₑ ^ (2 : ℝ)) = ∞ := by
          simpa [ENNReal.rpow_two] using htop
        rw [h2, ENNReal.top_rpow_of_pos (by norm_num)] at h
        exact lt_irrefl _ h
      have hpt_lim : ∀ z, Tendsto (fun N => ‖b z - ∑ q ∈ F N, bPiece q.1 z‖ₑ ^ 2)
          atTop (𝓝 0) := by
        intro z
        by_cases hz : z ∈ Ω
        · rw [hΩ_eq] at hz
          obtain ⟨q₀, hq₀, hzq₀⟩ := mem_iUnion₂.1 hz
          obtain ⟨N₀, hN₀⟩ := hF_cov ⟨q₀, hq₀⟩
          refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
          have hsum : ∑ q ∈ F N, bPiece q.1 z = bPiece q₀ z := by
            rw [Finset.sum_eq_single ⟨q₀, hq₀⟩
              (fun q' _ hq' => by
                dsimp only [bPiece]
                exact indicator_of_notMem (fun hz' =>
                  Set.disjoint_left.1 (hS_disj hq₀ q'.2 (fun h => hq' (Subtype.ext h.symm)))
                    hzq₀ hz') _)
              (fun hnot => absurd (hN₀ N hN) hnot)]
          rw [hsum, hb_of_mem ⟨q₀, hq₀⟩ z hzq₀, sub_self, eNorm_zero, zero_pow (by norm_num)]
        · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ => ?_
          have hsum : ∑ q ∈ F N, bPiece q.1 z = 0 :=
            Finset.sum_eq_zero fun q _ => by
              dsimp only [bPiece]
              exact indicator_of_notMem (fun hzq => hz (by rw [hΩ_eq]; exact mem_biUnion q.2 hzq)) _
          rw [hsum, hb_of_notMem z hz, sub_self, eNorm_zero, zero_pow (by norm_num)]
      have hbound : ∀ N, ∀ z, ‖b z - ∑ q ∈ F N, bPiece q.1 z‖ₑ ^ 2 ≤ ‖b z‖ₑ ^ 2 := by
        intro N z
        by_cases hz : z ∈ Ω
        · rw [hΩ_eq] at hz
          obtain ⟨q₀, hq₀, hzq₀⟩ := mem_iUnion₂.1 hz
          by_cases hmem : (⟨q₀, hq₀⟩ : S) ∈ F N
          · have hsum : ∑ q ∈ F N, bPiece q.1 z = bPiece q₀ z := by
              rw [Finset.sum_eq_single ⟨q₀, hq₀⟩
                (fun q' _ hq' => by
                  dsimp only [bPiece]
                  exact indicator_of_notMem (fun hz' =>
                    Set.disjoint_left.1 (hS_disj hq₀ q'.2 (fun h => hq' (Subtype.ext h.symm)))
                      hzq₀ hz') _)
                (fun hnot => absurd hmem hnot)]
            rw [hsum, hb_of_mem ⟨q₀, hq₀⟩ z hzq₀, sub_self, eNorm_zero, zero_pow (by norm_num)]
            exact zero_le
          · have hsum : ∑ q ∈ F N, bPiece q.1 z = 0 :=
              Finset.sum_eq_zero fun q hqF => by
                dsimp only [bPiece]
                have hne : q ≠ ⟨q₀, hq₀⟩ := fun heq => hmem (heq ▸ hqF)
                exact indicator_of_notMem (fun hz' =>
                  Set.disjoint_left.1
                    (hS_disj hq₀ q.2 (fun h => hne (Subtype.ext h.symm))) hzq₀ hz') _
            rw [hsum, sub_zero]
        · have hsum : ∑ q ∈ F N, bPiece q.1 z = 0 :=
            Finset.sum_eq_zero fun q _ => by
              dsimp only [bPiece]
              exact indicator_of_notMem (fun hzq => hz (by rw [hΩ_eq]; exact mem_biUnion q.2 hzq)) _
          rw [hsum, sub_zero]
      have hmeas_N : ∀ N, Measurable fun z =>
          (hb2.aestronglyMeasurable.mk b z -
            ∑ q ∈ F N, (hbPiece_L2 q).aestronglyMeasurable.mk (bPiece q.1) z) := fun N =>
        hb2.aestronglyMeasurable.stronglyMeasurable_mk.measurable.sub
          (Finset.measurable_sum _ fun q _ =>
            (hbPiece_L2 q).aestronglyMeasurable.stronglyMeasurable_mk.measurable)
      have hae_N : ∀ N, (fun z => ‖b z - ∑ q ∈ F N, bPiece q.1 z‖ₑ ^ 2) =ᵐ[volume]
          fun z => ‖hb2.aestronglyMeasurable.mk b z -
            ∑ q ∈ F N, (hbPiece_L2 q).aestronglyMeasurable.mk (bPiece q.1) z‖ₑ ^ 2 := by
        intro N
        have hfin : ∀ᵐ z, ∀ q ∈ F N,
            bPiece q.1 z = (hbPiece_L2 q).aestronglyMeasurable.mk (bPiece q.1) z :=
          (ae_ball_iff (F N).countable_toSet).2 fun q _ =>
            (hbPiece_L2 q).aestronglyMeasurable.ae_eq_mk
        filter_upwards [hb2.aestronglyMeasurable.ae_eq_mk, hfin] with z hbz hq
        rw [hbz, Finset.sum_congr rfl hq]
      have hdom_mk : ∫⁻ z, ‖hb2.aestronglyMeasurable.mk b z‖ₑ ^ 2 ≠ ∞ := by
        rwa [lintegral_congr_ae
          (hb2.aestronglyMeasurable.ae_eq_mk.mono fun z hz => by rw [hz])] at hdom
      have ht_mk : Tendsto (fun N => ∫⁻ z, ‖hb2.aestronglyMeasurable.mk b z -
          ∑ q ∈ F N, (hbPiece_L2 q).aestronglyMeasurable.mk (bPiece q.1) z‖ₑ ^ 2)
          atTop (𝓝 0) := by
        have h0 : (0 : ℝ≥0∞) = ∫⁻ _ : ℂ, (0 : ℝ≥0∞) := by simp
        rw [h0]
        refine tendsto_lintegral_of_dominated_convergence
          (fun z => ‖hb2.aestronglyMeasurable.mk b z‖ₑ ^ 2)
          (fun N => (hmeas_N N).eNorm.pow_const 2)
          (fun N => by
            filter_upwards [hae_N N, hb2.aestronglyMeasurable.ae_eq_mk] with z h1 h2
            rw [← h1, ← h2]; exact hbound N z)
          hdom_mk ?_
        have hall : ∀ᵐ z, ∀ q : S,
            bPiece q.1 z = (hbPiece_L2 q).aestronglyMeasurable.mk (bPiece q.1) z :=
          ae_all_iff.2 fun q => (hbPiece_L2 q).aestronglyMeasurable.ae_eq_mk
        filter_upwards [hb2.aestronglyMeasurable.ae_eq_mk, hall] with z hbz hq
        refine (hpt_lim z).congr fun N => ?_
        rw [hbz, Finset.sum_congr rfl fun q _ => hq q]
      exact ht_mk.congr fun N => (lintegral_congr_ae (hae_N N)).symm
    have hnorm_sq : ∀ N, ‖bSum N - hb2.toLp b‖ ^ 2 =
        (∫⁻ z, ‖b z - ∑ q ∈ F N, bPiece q.1 z‖ₑ ^ 2).toReal := by
      intro N
      have heq_Lp : eLpNorm ((bSum N - hb2.toLp b : Lp (α := ℂ) ℂ 2 volume) : ℂ → ℂ) 2 volume =
          (∫⁻ z, ‖b z - ∑ q ∈ F N, bPiece q.1 z‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
        have hae_sum : (bSum N : ℂ → ℂ) =ᵐ[volume] fun z => ∑ q ∈ F N, bPiece q.1 z := by
          have h1 := coeFn_finset_sum_Lp (F N) (fun q => (hbPiece_L2 q).toLp (bPiece q.1))
          have h2 : ∀ᵐ z, ∀ q ∈ F N,
              ((hbPiece_L2 q).toLp (bPiece q.1) : ℂ → ℂ) z = bPiece q.1 z :=
            (ae_ball_iff (F N).countable_toSet).2 fun q _ => (hbPiece_L2 q).coeFn_toLp
          filter_upwards [h1, h2] with z hz1 hz2
          rw [hz1, Finset.sum_congr rfl hz2]
        have hae_diff : ((bSum N - hb2.toLp b : Lp (α := ℂ) ℂ 2 volume) : ℂ → ℂ) =ᵐ[volume]
            fun z => (∑ q ∈ F N, bPiece q.1 z) - b z := by
          filter_upwards [Lp.coeFn_sub (bSum N) (hb2.toLp b), hae_sum, hb2.coeFn_toLp] with
            z hsub hs hb'
          simp only [Pi.sub_apply] at hsub; rw [hsub, hs, hb']
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          (Lp.aestronglyMeasurable _)]
        simp only [ENNReal.toReal_ofNat, one_div]
        congr 1
        refine lintegral_congr_ae (hae_diff.mono fun z hz => ?_)
        dsimp only
        rw [hz, ENNReal.rpow_two, ← eNorm_neg, neg_sub]
      rw [Lp.norm_def, heq_Lp, ← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul
        ENNReal.toReal_nonneg]
      norm_num
    have ht_sq : Tendsto (fun N => ‖bSum N - hb2.toLp b‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [hnorm_sq]
      have h := (ENNReal.tendsto_toReal (by norm_num : (0 : ℝ≥0∞) ≠ ∞)).comp hL2_sq
      simpa [Function.comp_def] using h
    have ht_sqrt := (Real.continuous_sqrt.tendsto 0).comp ht_sq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using ht_sqrt
  have hBb_ae_le : ∀ᵐ z, ‖(beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ ≤
      ∑' q : S, ‖(beurlingL2 ((hbPiece_L2 q).toLp (bPiece q.1)) : ℂ → ℂ) z‖ₑ := by
    have hBtend : Tendsto (fun N => beurlingL2 (bSum N)) atTop (𝓝 (beurlingL2 (hb2.toLp b))) :=
      beurlingL2.continuous.tendsto _ |>.comp hbSum_tendsto
    have heLp : Tendsto (fun N =>
        eLpNorm (fun z => (beurlingL2 (bSum N) : ℂ → ℂ) z -
          (beurlingL2 (hb2.toLp b) : ℂ → ℂ) z) 2 volume) atTop (𝓝 0) := by
      have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hBtend
      rw [ENNReal.tendsto_nhds_zero]
      intro η hη
      have ⟨δ, hδ, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ η := by
        rcases eq_or_ne η ∞ with rfl | hfin
        · exact ⟨1, one_pos, le_top⟩
        · refine ⟨η.toReal / 2, half_pos (ENNReal.toReal_pos hη.ne' hfin), ?_⟩
          rw [ENNReal.ofReal_le_iff_le_toReal hfin]
          linarith [ENNReal.toReal_pos hη.ne' hfin]
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h1 δ hδ
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      have hdist : ‖beurlingL2 (bSum n) - beurlingL2 (hb2.toLp b)‖ < δ := by
        simpa [Real.dist_eq] using hN n hn
      have hcongr : eLpNorm (fun z => (beurlingL2 (bSum n) : ℂ → ℂ) z -
          (beurlingL2 (hb2.toLp b) : ℂ → ℂ) z) 2 volume =
          ENNReal.ofReal ‖beurlingL2 (bSum n) - beurlingL2 (hb2.toLp b)‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (beurlingL2 (bSum n)) (beurlingL2 (hb2.toLp b))] with z hz
        simp only [Pi.sub_apply] at hz; rw [hz]
      rw [hcongr]
      exact (ENNReal.ofReal_le_ofReal hdist.le).trans hδ_le
    have htm := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) heLp
    obtain ⟨ns, _, hns_ae⟩ := htm.exists_seq_tendsto_ae
    have hlin : ∀ N, (beurlingL2 (bSum N) : ℂ → ℂ) =ᵐ[volume]
        fun z => ∑ q ∈ F N, (beurlingL2 ((hbPiece_L2 q).toLp (bPiece q.1)) : ℂ → ℂ) z := by
      intro N
      have hmap : beurlingL2 (bSum N) =
          ∑ q ∈ F N, beurlingL2 ((hbPiece_L2 q).toLp (bPiece q.1)) := map_sum beurlingL2 _ _
      rw [hmap]
      exact coeFn_finset_sum_Lp (F N) (fun q => beurlingL2 ((hbPiece_L2 q).toLp (bPiece q.1)))
    filter_upwards [hns_ae, ae_all_iff.2 hlin] with z hz_lim hz_lin
    have hle_n : ∀ n, ‖(beurlingL2 (bSum (ns n)) : ℂ → ℂ) z‖ₑ ≤
        ∑' q : S, ‖(beurlingL2 ((hbPiece_L2 q).toLp (bPiece q.1)) : ℂ → ℂ) z‖ₑ := by
      intro n
      rw [hz_lin (ns n)]
      exact (eNorm_sum_le _ _).trans (sum_le_tsum (F (ns n)))
    have ht_eNorm : Tendsto (fun n => ‖(beurlingL2 (bSum (ns n)) : ℂ → ℂ) z‖ₑ)
        atTop (𝓝 ‖(beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ) :=
      (continuous_eNorm.tendsto _).comp hz_lim
    exact le_of_tendsto' ht_eNorm hle_n
  set ΩStar : Set ℂ :=
    ⋃ q ∈ S, Metric.closedBall (dyadicCenter q.1 q.2) (2 * ((2 : ℝ) ^ q.1)⁻¹) with hΩStar
  have hΩStar_meas : MeasurableSet ΩStar :=
    MeasurableSet.biUnion hS_count fun q _ => Metric.isClosed_closedBall.measurableSet
  have hvol_ΩStar : c * volume ΩStar ≤ 16 * ∫⁻ w, ‖f w‖ₑ := by
    have hpi : 4 * Real.pi ≤ 16 := by linarith [Real.pi_lt_four]
    have hvol_ball : ∀ q : ℤ × ℤ × ℤ,
        volume (Metric.closedBall (dyadicCenter q.1 q.2) (2 * ((2 : ℝ) ^ q.1)⁻¹)) ≤
          16 * volume (Q q) := by
      intro q
      rw [volume_closedBall_complex, volume_dyadicSquare]
      have hℓpos : 0 < ((2 : ℝ) ^ q.1)⁻¹ := inv_pos.2 (zpow_pos two_pos q.1)
      rw [ENNReal.ofReal_mul (by norm_num), mul_pow, ← ENNReal.ofReal_pow hℓpos.le 2,
        mul_right_comm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by norm_num) 2,
        ← ENNReal.ofReal_mul (by norm_num)]
      have hcoe : (NNReal.pi : ℝ) = Real.pi := rfl
      rw [hcoe]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      rw [← ENNReal.ofReal_ofNat 16]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc c * volume ΩStar
        ≤ c * ∑' q : S, volume (Metric.closedBall (dyadicCenter q.1.1 q.1.2)
            (2 * ((2 : ℝ) ^ q.1.1)⁻¹)) := by
          gcongr
          exact measure_biUnion_le volume hS_count _
      _ ≤ c * ∑' q : S, 16 * volume (Q q.1) := by
          gcongr with q; exact hvol_ball q.1
      _ = 16 * (c * ∑' q : S, volume (Q q.1)) := by
          rw [ENNReal.tsum_mul_left]; ring
      _ = 16 * (c * volume Ω) := by
          rw [hΩ_eq, measure_biUnion hS_count hS_disj (fun q _ => measurableSet_dyadicSquare _ _)]
      _ ≤ 16 * ∫⁻ w, ‖f w‖ₑ := by
          gcongr; exact dyadicMaximal2D_weak_one_one f c
  have hgood_vol : c * volume {z : ℂ | c / 2 < ‖(beurlingL2 (hg2.toLp g) : ℂ → ℂ) z‖ₑ} ≤
      16 * ∫⁻ w, ‖f w‖ₑ := by
    have hc2_0 : c / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hc0, ENNReal.ofNat_ne_top⟩
    have hc2_t : c / 2 ≠ ∞ := ENNReal.div_ne_top hct (by norm_num)
    have hcheb : (c / 2) ^ 2 * volume {z : ℂ | c / 2 < ‖(beurlingL2 (hg2.toLp g) : ℂ → ℂ) z‖ₑ} ≤
        ∫⁻ z, ‖(beurlingL2 (hg2.toLp g) : ℂ → ℂ) z‖ₑ ^ 2 := by
      have hge := mul_meas_ge_le_lintegral₀
        ((Lp.aestronglyMeasurable (beurlingL2 (hg2.toLp g))).eNorm.pow_const 2) ((c / 2) ^ 2)
      have hsub : {z : ℂ | c / 2 < ‖(beurlingL2 (hg2.toLp g) : ℂ → ℂ) z‖ₑ} ⊆
          {z : ℂ | (c / 2) ^ 2 ≤ ‖(beurlingL2 (hg2.toLp g) : ℂ → ℂ) z‖ₑ ^ 2} := fun z hz =>
        show (c / 2) ^ 2 ≤ ‖(beurlingL2 (hg2.toLp g) : ℂ → ℂ) z‖ₑ ^ 2 from
          pow_le_pow_left' (le_of_lt hz) 2
      exact (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans hge
    have hisom : ∫⁻ z, ‖(beurlingL2 (hg2.toLp g) : ℂ → ℂ) z‖ₑ ^ 2 = ∫⁻ z, ‖g z‖ₑ ^ 2 := by
      have hnorm : eLpNorm (beurlingL2 (hg2.toLp g) : ℂ → ℂ) 2 volume = eLpNorm g 2 volume := by
        have h1 : ‖beurlingL2 (hg2.toLp g)‖ = ‖hg2.toLp g‖ := beurlingL2.norm_map _
        rw [Lp.norm_def, Lp.norm_def] at h1
        have h2 := congrArg ENNReal.ofReal h1
        rw [ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
          ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)] at h2
        exact h2.trans (eLpNorm_congr_ae hg2.coeFn_toLp)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          (Lp.aestronglyMeasurable _),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hg2.aestronglyMeasurable] at hnorm
      simp only [ENNReal.toReal_ofNat, one_div] at hnorm
      have hsq := congrArg (fun x : ℝ≥0∞ => x ^ (2 : ℝ)) hnorm
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
        ENNReal.rpow_one, ENNReal.rpow_one] at hsq
      simpa only [ENNReal.rpow_two] using hsq
    have hmul : (c / 2) ^ 2 * volume {z : ℂ | c / 2 < ‖(beurlingL2 (hg2.toLp g) : ℂ → ℂ) z‖ₑ} ≤
        4 * c * ∫⁻ w, ‖f w‖ₑ := hcheb.trans (hisom ▸ hg_L2_sq)
    have hfactor : c = (4 * c⁻¹) * (c / 2) ^ 2 := by
      rw [sq, ENNReal.div_eq_inv_mul]
      have h4 : (4 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) = 1 := by
        rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top),
          show (2 : ℝ≥0∞) * 2 = 4 by norm_num, ENNReal.mul_inv_cancel (by norm_num)
            ENNReal.ofNat_ne_top]
      calc c = 1 * (c⁻¹ * c) * c := by
            rw [ENNReal.inv_mul_cancel hc0 hct, mul_one, one_mul]
        _ = (4 * ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹)) * (c⁻¹ * c) * c := by rw [h4]
        _ = (4 * c⁻¹) * ((2 : ℝ≥0∞)⁻¹ * c * ((2 : ℝ≥0∞)⁻¹ * c)) := by ring
    calc c * volume {z : ℂ | c / 2 < ‖(beurlingL2 (hg2.toLp g) : ℂ → ℂ) z‖ₑ}
        = (4 * c⁻¹) * ((c / 2) ^ 2 *
            volume {z : ℂ | c / 2 < ‖(beurlingL2 (hg2.toLp g) : ℂ → ℂ) z‖ₑ}) := by
          rw [← mul_assoc, ← hfactor]
      _ ≤ (4 * c⁻¹) * (4 * c * ∫⁻ w, ‖f w‖ₑ) := mul_le_mul_of_nonneg_left hmul zero_le
      _ = 16 * (c⁻¹ * c) * ∫⁻ w, ‖f w‖ₑ := by ring
      _ = 16 * ∫⁻ w, ‖f w‖ₑ := by rw [ENNReal.inv_mul_cancel hc0 hct, mul_one]
  have hbad_out : c * volume ({z : ℂ | c / 2 < ‖(beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ} ∩ ΩStarᶜ) ≤
      40 * ∫⁻ w, ‖f w‖ₑ := by
    have hL1_out : ∫⁻ z in ΩStarᶜ, ‖(beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ ≤
        20 * ∫⁻ w, ‖f w‖ₑ := by
      calc ∫⁻ z in ΩStarᶜ, ‖(beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ
          ≤ ∫⁻ z in ΩStarᶜ, ∑' q : S,
              ‖(beurlingL2 ((hbPiece_L2 q).toLp (bPiece q.1)) : ℂ → ℂ) z‖ₑ :=
            lintegral_mono_ae (ae_restrict_of_ae hBb_ae_le)
        _ = ∑' q : S, ∫⁻ z in ΩStarᶜ,
              ‖(beurlingL2 ((hbPiece_L2 q).toLp (bPiece q.1)) : ℂ → ℂ) z‖ₑ :=
            lintegral_tsum fun q => (Lp.aestronglyMeasurable _).eNorm.restrict
        _ ≤ ∑' q : S, ∫⁻ z in (Metric.closedBall (dyadicCenter q.1.1 q.1.2)
              (2 * ((2 : ℝ) ^ q.1.1)⁻¹))ᶜ,
              ‖(beurlingL2 ((hbPiece_L2 q).toLp (bPiece q.1)) : ℂ → ℂ) z‖ₑ := by
            refine tsum_le_tsum fun q => lintegral_mono_set ?_
            exact compl_subset_compl.2 (subset_biUnion_of_mem
              (u := fun q : ℤ × ℤ × ℤ =>
                Metric.closedBall (dyadicCenter q.1 q.2) (2 * ((2 : ℝ) ^ q.1)⁻¹)) q.2)
        _ ≤ ∑' q : S, 10 * ∫⁻ w, ‖bPiece q.1 w‖ₑ := by
            refine tsum_le_tsum fun q =>
              lintegral_beurlingL2_bad_piece_le (hbPiece_int q) (hbPiece_L2 q)
                (fun w hw => by dsimp only [bPiece, Q]; exact indicator_of_notMem hw _)
                (hbPiece_zero q)
        _ ≤ ∑' q : S, 10 * (2 * ∫⁻ w in Q q.1, ‖f w‖ₑ) := by
            refine tsum_le_tsum fun q => mul_le_mul_of_nonneg_left (hbPiece_L1 q) zero_le
        _ = 20 * ∑' q : S, ∫⁻ w in Q q.1, ‖f w‖ₑ := by
            simp_rw [← mul_assoc, show (10 : ℝ≥0∞) * 2 = 20 by norm_num, ENNReal.tsum_mul_left]
        _ = 20 * ∫⁻ w in Ω, ‖f w‖ₑ := by
            rw [hΩ_eq, lintegral_biUnion hS_count
              (fun q _ => measurableSet_dyadicSquare _ _) hS_disj]
        _ ≤ 20 * ∫⁻ w, ‖f w‖ₑ := mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
    have hmarkov : (c / 2) *
        volume ({z : ℂ | c / 2 < ‖(beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ} ∩ ΩStarᶜ) ≤
        ∫⁻ z in ΩStarᶜ, ‖(beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ := by
      have hge := mul_meas_ge_le_lintegral₀ (μ := volume.restrict ΩStarᶜ)
        (Lp.aestronglyMeasurable (beurlingL2 (hb2.toLp b))).eNorm.restrict (c / 2)
      have hmeas_eq : volume ({z : ℂ | c / 2 < ‖(beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ} ∩ ΩStarᶜ) ≤
          (volume.restrict ΩStarᶜ) {z : ℂ | c / 2 ≤ ‖(beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ} := by
        rw [Measure.restrict_apply' hΩStar_meas.compl]
        have hsub : {z : ℂ | c / 2 < ‖(beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ} ∩ ΩStarᶜ ⊆
            {z : ℂ | c / 2 ≤ ‖(beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ} ∩ ΩStarᶜ :=
          inter_subset_inter_left _ fun z hz =>
            show c / 2 ≤ ‖(beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ from le_of_lt hz
        exact measure_mono hsub
      exact (mul_le_mul_of_nonneg_left hmeas_eq zero_le).trans hge
    calc c * volume ({z : ℂ | c / 2 < ‖(beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ} ∩ ΩStarᶜ)
        = 2 * ((c / 2) *
            volume ({z : ℂ | c / 2 < ‖(beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ} ∩ ΩStarᶜ)) := by
          rw [← mul_assoc, ENNReal.mul_div_cancel (by norm_num) ENNReal.ofNat_ne_top]
      _ ≤ 2 * (20 * ∫⁻ w, ‖f w‖ₑ) :=
          mul_le_mul_of_nonneg_left (hmarkov.trans hL1_out) zero_le
      _ = 40 * ∫⁻ w, ‖f w‖ₑ := by ring
  have hadd_Lp : hf2.toLp f = hg2.toLp g + hb2.toLp b := by
    apply Lp.ext
    filter_upwards [hf2.coeFn_toLp, Lp.coeFn_add (hg2.toLp g) (hb2.toLp b),
      hg2.coeFn_toLp, hb2.coeFn_toLp] with z hf' hadd hg' hb'
    simp only [Pi.add_apply] at hadd
    rw [hf', hadd, hg', hb']
    simp [b]
  have hB_ae : ∀ᵐ z, (beurlingL2 (hf2.toLp f) : ℂ → ℂ) z =
      (beurlingL2 (hg2.toLp g) : ℂ → ℂ) z + (beurlingL2 (hb2.toLp b) : ℂ → ℂ) z := by
    rw [hadd_Lp, map_add]
    exact Lp.coeFn_add (beurlingL2 (hg2.toLp g)) (beurlingL2 (hb2.toLp b))
  have hvol_split : volume {z : ℂ | c < ‖(beurlingL2 (hf2.toLp f) : ℂ → ℂ) z‖ₑ} ≤
      volume {z : ℂ | c / 2 < ‖(beurlingL2 (hg2.toLp g) : ℂ → ℂ) z‖ₑ} +
      volume ΩStar +
      volume ({z : ℂ | c / 2 < ‖(beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ} ∩ ΩStarᶜ) := by
    have hsub_ae : ∀ᵐ z, z ∈ {z : ℂ | c < ‖(beurlingL2 (hf2.toLp f) : ℂ → ℂ) z‖ₑ} →
        z ∈ {z : ℂ | c / 2 < ‖(beurlingL2 (hg2.toLp g) : ℂ → ℂ) z‖ₑ} ∪
          (ΩStar ∪ ({z : ℂ | c / 2 < ‖(beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ} ∩ ΩStarᶜ)) := by
      filter_upwards [hB_ae] with z hz hlt
      simp only [mem_ofPred_eq, mem_union, mem_inter_iff] at hlt ⊢
      by_cases h1 : c / 2 < ‖(beurlingL2 (hg2.toLp g) : ℂ → ℂ) z‖ₑ
      · exact Or.inl h1
      · right
        by_cases h2 : z ∈ ΩStar
        · exact Or.inl h2
        · refine Or.inr ⟨?_, h2⟩
          by_contra h3
          push Not at h1 h3
          have htri : ‖(beurlingL2 (hf2.toLp f) : ℂ → ℂ) z‖ₑ ≤ c := by
            rw [hz]
            calc ‖(beurlingL2 (hg2.toLp g) : ℂ → ℂ) z + (beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ
                ≤ ‖(beurlingL2 (hg2.toLp g) : ℂ → ℂ) z‖ₑ +
                    ‖(beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ := eNorm_add_le _ _
              _ ≤ c / 2 + c / 2 := add_le_add h1 h3
              _ = c := ENNReal.add_halves c
          exact (hlt.trans_le htri).false
    calc volume {z : ℂ | c < ‖(beurlingL2 (hf2.toLp f) : ℂ → ℂ) z‖ₑ}
        ≤ volume ({z : ℂ | c / 2 < ‖(beurlingL2 (hg2.toLp g) : ℂ → ℂ) z‖ₑ} ∪
            (ΩStar ∪ ({z : ℂ | c / 2 < ‖(beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ} ∩ ΩStarᶜ))) :=
          measure_mono_ae hsub_ae
      _ ≤ volume {z : ℂ | c / 2 < ‖(beurlingL2 (hg2.toLp g) : ℂ → ℂ) z‖ₑ} +
            (volume ΩStar +
              volume ({z : ℂ | c / 2 < ‖(beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ} ∩ ΩStarᶜ)) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ = _ := (add_assoc _ _ _).symm
  calc c * volume {z : ℂ | c < ‖(beurlingL2 (hf2.toLp f) : ℂ → ℂ) z‖ₑ}
      ≤ c * (volume {z : ℂ | c / 2 < ‖(beurlingL2 (hg2.toLp g) : ℂ → ℂ) z‖ₑ} +
          volume ΩStar +
          volume ({z : ℂ | c / 2 < ‖(beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ} ∩ ΩStarᶜ)) :=
        mul_le_mul_of_nonneg_left hvol_split zero_le
    _ = c * volume {z : ℂ | c / 2 < ‖(beurlingL2 (hg2.toLp g) : ℂ → ℂ) z‖ₑ} +
          c * volume ΩStar +
          c * volume ({z : ℂ | c / 2 < ‖(beurlingL2 (hb2.toLp b) : ℂ → ℂ) z‖ₑ} ∩ ΩStarᶜ) := by
        ring
    _ ≤ 16 * (∫⁻ w, ‖f w‖ₑ) + 16 * (∫⁻ w, ‖f w‖ₑ) + 40 * (∫⁻ w, ‖f w‖ₑ) :=
        add_le_add (add_le_add hgood_vol hvol_ΩStar) hbad_out
    _ = 72 * ∫⁻ w, ‖f w‖ₑ := by ring

/-! #### Marcinkiewicz interpolation (`1 < p < 2`), duality (`2 < p`), and `L^p` extension -/

private lemma lintegral_Ioi_rpow_tail (a : ℝ≥0∞) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | a ≤ ENNReal.ofReal t}.indicator (fun _ => a ^ 2) t *
          ENNReal.ofReal (4 * p * t ^ (p - 3)) ≤
      ENNReal.ofReal (4 * p / (2 - p)) * a ^ p := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [ENNReal.zero_rpow_of_pos hp0]
  rcases eq_or_ne a ∞ with rfl | hat
  · have hzero : ∀ t ∈ Ioi (0 : ℝ),
        {t : ℝ | (∞ : ℝ≥0∞) ≤ ENNReal.ofReal t}.indicator (fun _ => (∞ : ℝ≥0∞) ^ 2) t *
          ENNReal.ofReal (4 * p * t ^ (p - 3)) = 0 := fun t _ => by
      have hnm : t ∉ {t : ℝ | (∞ : ℝ≥0∞) ≤ ENNReal.ofReal t} := by
        simp [ENNReal.ofReal_ne_top]
      rw [indicator_of_notMem hnm, zero_mul]
    rw [setLIntegral_congr_fun measurableSet_Ioi hzero, lintegral_zero]
    exact zero_le
  set x : ℝ := a.toReal with hxdef
  have hx : 0 < x := ENNReal.toReal_pos ha0 hat
  have hax : a = ENNReal.ofReal x := (ENNReal.ofReal_toReal hat).symm
  have hset : ∀ t ∈ Ioi (0 : ℝ),
      {t : ℝ | a ≤ ENNReal.ofReal t}.indicator (fun _ => a ^ 2) t *
        ENNReal.ofReal (4 * p * t ^ (p - 3)) =
      a ^ 2 * (Ici x).indicator (fun t => ENNReal.ofReal (4 * p * t ^ (p - 3))) t := by
    intro t ht
    have hiff : a ≤ ENNReal.ofReal t ↔ x ≤ t := by
      rw [hax, ENNReal.ofReal_le_ofReal_iff (le_of_lt ht)]
    by_cases h : x ≤ t
    · rw [indicator_of_mem (show t ∈ {t : ℝ | a ≤ ENNReal.ofReal t} from hiff.2 h),
        indicator_of_mem (show t ∈ Ici x from h)]
    · rw [indicator_of_notMem
          (show t ∉ {t : ℝ | a ≤ ENNReal.ofReal t} from fun h' => h (hiff.1 h')),
        indicator_of_notMem (show t ∉ Ici x from h), zero_mul, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi hset,
    lintegral_const_mul' _ _ (ENNReal.pow_ne_top hat), lintegral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici]
  have hinter : Ici x ∩ Ioi (0 : ℝ) = Ici x := inter_eq_left.2 fun t ht => hx.trans_le ht
  rw [hinter, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have hint : IntegrableOn (fun t : ℝ => 4 * p * t ^ (p - 3)) (Ioi x) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hx).const_mul (4 * p)
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hx]
    have hcalc : 4 * p * (-x ^ (p - 3 + 1) / (p - 3 + 1)) = 4 * p / (2 - p) * x ^ (p - 2) := by
      have h1 : p - 3 + 1 = -(2 - p) := by ring
      have h2 : -(2 - p) ≠ 0 := by linarith
      rw [h1, show -(2 - p) = p - 2 by ring]
      have h2' : p - 2 ≠ 0 := by linarith
      have h3 : 2 - p ≠ 0 := by linarith
      field_simp; ring
    have hexp : x ^ 2 * x ^ (p - 2) = x ^ p := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]
      congr 1; ring
    rw [hcalc, ENNReal.ofReal_mul (by positivity), hax, ← ENNReal.ofReal_pow hx.le 2,
      mul_left_comm, ← ENNReal.ofReal_mul (sq_nonneg x), hexp, ENNReal.ofReal_rpow_of_pos hx]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (hx.trans ht).le _)

private theorem eLpNorm_beurlingL2_le_of_lt_two {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {f : ℂ → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    eLpNorm (beurlingL2 (hf2.toLp f) : ℂ → ℂ) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((144 * p / (p - 1) + 4 * p / (2 - p)) ^ (1 / p)) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  set u : ℂ → ℂ := (beurlingL2 (hf2.toLp f) : ℂ → ℂ) with hudef
  set u' : ℂ → ℂ := (Lp.aestronglyMeasurable _).mk u with hu'def
  have hu_ae : u =ᵐ[volume] u' := (Lp.aestronglyMeasurable _).ae_eq_mk
  have hu'_meas : Measurable (fun z => ‖u' z‖ₑ) :=
    (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable.eNorm
  have hstep : ∀ t ∈ Ioi (0 : ℝ),
      volume {z : ℂ | ENNReal.ofReal t < ‖u' z‖ₑ} * ENNReal.ofReal (p * t ^ (p - 1)) ≤
        (∫⁻ w, {w : ℂ | ENNReal.ofReal t < ‖f w‖ₑ}.indicator (fun w => ‖f w‖ₑ) w *
          ENNReal.ofReal (144 * p * t ^ (p - 2))) +
        (∫⁻ w, {w : ℂ | ‖f w‖ₑ ≤ ENNReal.ofReal t}.indicator (fun w => ‖f w‖ₑ ^ 2) w *
          ENNReal.ofReal (4 * p * t ^ (p - 3))) := by
    intro t ht
    have ht2 : 0 < t / 2 := half_pos ht
    have hs0 : ENNReal.ofReal (t / 2) ≠ 0 := (ENNReal.ofReal_pos.2 ht2).ne'
    have h2s : ENNReal.ofReal t = 2 * ENNReal.ofReal (t / 2) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    set A : Set ℂ := {w : ℂ | ENNReal.ofReal t < ‖f w‖ₑ} with hAdef
    have hA_meas : NullMeasurableSet A volume :=
      nullMeasurableSet_lt aemeasurable_const hf1.aestronglyMeasurable.eNorm
    set f' : ℂ → ℂ := hf1.aestronglyMeasurable.mk f
    have hf_ae : f =ᵐ[volume] f' := hf1.aestronglyMeasurable.ae_eq_mk
    have hf'_meas : Measurable (fun w => ‖f' w‖ₑ) :=
      hf1.aestronglyMeasurable.stronglyMeasurable_mk.measurable.eNorm
    set B : Set ℂ := {w : ℂ | ENNReal.ofReal t < ‖f' w‖ₑ}
    have hB_meas : MeasurableSet B := measurableSet_lt measurable_const hf'_meas
    set f₁ : ℂ → ℂ := B.indicator f'
    set f₂ : ℂ → ℂ := Bᶜ.indicator f'
    have hf'1 : Integrable f' volume := hf1.congr hf_ae
    have hf'2 : MemLp f' 2 volume := hf2.ae_eq hf_ae
    have hf₁_1 : Integrable f₁ volume := hf'1.indicator hB_meas
    have hf₁_2 : MemLp f₁ 2 volume := hf'2.indicator hB_meas.nullMeasurableSet
    have hf₂_2 : MemLp f₂ 2 volume := hf'2.indicator hB_meas.compl.nullMeasurableSet
    have hsum_Lp : hf2.toLp f = hf₁_2.toLp f₁ + hf₂_2.toLp f₂ := by
      apply Lp.ext
      filter_upwards [hf2.coeFn_toLp, Lp.coeFn_add (hf₁_2.toLp f₁) (hf₂_2.toLp f₂),
        hf₁_2.coeFn_toLp, hf₂_2.coeFn_toLp, hf_ae] with w h1 hadd h2 h3 hfe
      simp only [Pi.add_apply] at hadd
      rw [h1, hadd, h2, h3, hfe]
      by_cases hw : w ∈ B <;> simp [f₁, f₂, hw]
    have hB_ae : ∀ᵐ z, u' z =
        (beurlingL2 (hf₁_2.toLp f₁) : ℂ → ℂ) z + (beurlingL2 (hf₂_2.toLp f₂) : ℂ → ℂ) z := by
      have h1 : (beurlingL2 (hf2.toLp f) : ℂ → ℂ) =ᵐ[volume]
          fun z => (beurlingL2 (hf₁_2.toLp f₁) : ℂ → ℂ) z +
            (beurlingL2 (hf₂_2.toLp f₂) : ℂ → ℂ) z := by
        rw [hsum_Lp, map_add]
        exact Lp.coeFn_add (beurlingL2 (hf₁_2.toLp f₁)) (beurlingL2 (hf₂_2.toLp f₂))
      filter_upwards [hu_ae, h1] with z hzu h1z
      rw [← hzu, hudef, h1z]
    have hvol_le : volume {z : ℂ | ENNReal.ofReal t < ‖u' z‖ₑ} ≤
        volume {z : ℂ | ENNReal.ofReal (t / 2) < ‖(beurlingL2 (hf₁_2.toLp f₁) : ℂ → ℂ) z‖ₑ} +
        volume {z : ℂ | ENNReal.ofReal (t / 2) < ‖(beurlingL2 (hf₂_2.toLp f₂) : ℂ → ℂ) z‖ₑ} := by
      have hsub_ae : ∀ᵐ z, z ∈ {z : ℂ | ENNReal.ofReal t < ‖u' z‖ₑ} →
          z ∈ {z : ℂ | ENNReal.ofReal (t / 2) < ‖(beurlingL2 (hf₁_2.toLp f₁) : ℂ → ℂ) z‖ₑ} ∪
            {z : ℂ | ENNReal.ofReal (t / 2) < ‖(beurlingL2 (hf₂_2.toLp f₂) : ℂ → ℂ) z‖ₑ} := by
        filter_upwards [hB_ae] with z hz hlt
        simp only [mem_ofPred_eq, mem_union] at hlt ⊢
        by_contra h
        push Not at h
        have htri : ‖u' z‖ₑ ≤ ENNReal.ofReal t := by
          rw [hz, h2s, two_mul]
          exact (eNorm_add_le _ _).trans (add_le_add h.1 h.2)
        exact (hlt.trans_le htri).false
      exact (measure_mono_ae hsub_ae).trans (measure_union_le _ _)
    have hweak1 : volume {z : ℂ | ENNReal.ofReal (t / 2) <
          ‖(beurlingL2 (hf₁_2.toLp f₁) : ℂ → ℂ) z‖ₑ} ≤
        (ENNReal.ofReal (t / 2))⁻¹ * (72 * ∫⁻ w, ‖f₁ w‖ₑ) := by
      calc volume {z : ℂ | ENNReal.ofReal (t / 2) < ‖(beurlingL2 (hf₁_2.toLp f₁) : ℂ → ℂ) z‖ₑ}
          = (ENNReal.ofReal (t / 2))⁻¹ * (ENNReal.ofReal (t / 2) *
              volume {z : ℂ | ENNReal.ofReal (t / 2) <
                ‖(beurlingL2 (hf₁_2.toLp f₁) : ℂ → ℂ) z‖ₑ}) :=
            (ENNReal.inv_mul_cancel_left hs0 ENNReal.ofReal_ne_top).symm
        _ ≤ (ENNReal.ofReal (t / 2))⁻¹ * (72 * ∫⁻ w, ‖f₁ w‖ₑ) :=
            mul_le_mul_of_nonneg_left
              (beurlingL2_weak_one_one hf₁_1 hf₁_2 (ENNReal.ofReal (t / 2))) zero_le
    have hcheb2 : volume {z : ℂ | ENNReal.ofReal (t / 2) <
          ‖(beurlingL2 (hf₂_2.toLp f₂) : ℂ → ℂ) z‖ₑ} ≤
        ((ENNReal.ofReal (t / 2)) ^ 2)⁻¹ * ∫⁻ w, ‖f₂ w‖ₑ ^ 2 := by
      have hs2_0 : (ENNReal.ofReal (t / 2)) ^ 2 ≠ 0 := pow_ne_zero 2 hs0
      have hs2_t : (ENNReal.ofReal (t / 2)) ^ 2 ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      have hge := mul_meas_ge_le_lintegral₀
        ((Lp.aestronglyMeasurable (beurlingL2 (hf₂_2.toLp f₂))).eNorm.pow_const 2)
        ((ENNReal.ofReal (t / 2)) ^ 2)
      have hsub : {z : ℂ | ENNReal.ofReal (t / 2) < ‖(beurlingL2 (hf₂_2.toLp f₂) : ℂ → ℂ) z‖ₑ} ⊆
          {z : ℂ | (ENNReal.ofReal (t / 2)) ^ 2 ≤
            ‖(beurlingL2 (hf₂_2.toLp f₂) : ℂ → ℂ) z‖ₑ ^ 2} :=
        fun z hz => show (ENNReal.ofReal (t / 2)) ^ 2 ≤
          ‖(beurlingL2 (hf₂_2.toLp f₂) : ℂ → ℂ) z‖ₑ ^ 2 from pow_le_pow_left' (le_of_lt hz) 2
      have hisom : ∫⁻ z, ‖(beurlingL2 (hf₂_2.toLp f₂) : ℂ → ℂ) z‖ₑ ^ 2 = ∫⁻ w, ‖f₂ w‖ₑ ^ 2 := by
        have hnorm : eLpNorm (beurlingL2 (hf₂_2.toLp f₂) : ℂ → ℂ) 2 volume =
            eLpNorm f₂ 2 volume := by
          have h1 : ‖beurlingL2 (hf₂_2.toLp f₂)‖ = ‖hf₂_2.toLp f₂‖ := beurlingL2.norm_map _
          rw [Lp.norm_def, Lp.norm_def] at h1
          have h2 := congrArg ENNReal.ofReal h1
          rw [ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
            ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)] at h2
          exact h2.trans (eLpNorm_congr_ae hf₂_2.coeFn_toLp)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            (Lp.aestronglyMeasurable _),
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            hf₂_2.aestronglyMeasurable] at hnorm
        simp only [ENNReal.toReal_ofNat, one_div] at hnorm
        have hsq := congrArg (fun x : ℝ≥0∞ => x ^ (2 : ℝ)) hnorm
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
          ENNReal.rpow_one, ENNReal.rpow_one] at hsq
        simpa only [ENNReal.rpow_two] using hsq
      calc volume {z : ℂ | ENNReal.ofReal (t / 2) < ‖(beurlingL2 (hf₂_2.toLp f₂) : ℂ → ℂ) z‖ₑ}
          = ((ENNReal.ofReal (t / 2)) ^ 2)⁻¹ * ((ENNReal.ofReal (t / 2)) ^ 2 *
              volume {z : ℂ | ENNReal.ofReal (t / 2) <
                ‖(beurlingL2 (hf₂_2.toLp f₂) : ℂ → ℂ) z‖ₑ}) :=
            (ENNReal.inv_mul_cancel_left hs2_0 hs2_t).symm
        _ ≤ ((ENNReal.ofReal (t / 2)) ^ 2)⁻¹ * ∫⁻ w, ‖f₂ w‖ₑ ^ 2 := by
            rw [← hisom]
            exact mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans hge) zero_le
    have hf₁_eq : ∫⁻ w, ‖f₁ w‖ₑ =
        ∫⁻ w, {w : ℂ | ENNReal.ofReal t < ‖f w‖ₑ}.indicator (fun w => ‖f w‖ₑ) w := by
      refine lintegral_congr_ae (hf_ae.mono fun w hw => ?_)
      by_cases h : ENNReal.ofReal t < ‖f' w‖ₑ
      · have h' : ENNReal.ofReal t < ‖f w‖ₑ := by rwa [hw]
        simp only [f₁, B, indicator_of_mem (show w ∈ {w : ℂ | ENNReal.ofReal t < ‖f' w‖ₑ} from h),
          indicator_of_mem (show w ∈ {w : ℂ | ENNReal.ofReal t < ‖f w‖ₑ} from h'), hw]
      · have h' : ¬ ENNReal.ofReal t < ‖f w‖ₑ := by rwa [hw]
        simp only [f₁, B,
          indicator_of_notMem (show w ∉ {w : ℂ | ENNReal.ofReal t < ‖f' w‖ₑ} from h),
          indicator_of_notMem (show w ∉ {w : ℂ | ENNReal.ofReal t < ‖f w‖ₑ} from h'), eNorm_zero]
    have hf₂_eq : ∫⁻ w, ‖f₂ w‖ₑ ^ 2 =
        ∫⁻ w, {w : ℂ | ‖f w‖ₑ ≤ ENNReal.ofReal t}.indicator (fun w => ‖f w‖ₑ ^ 2) w := by
      refine lintegral_congr_ae (hf_ae.mono fun w hw => ?_)
      by_cases h : ‖f' w‖ₑ ≤ ENNReal.ofReal t
      · have h' : ‖f w‖ₑ ≤ ENNReal.ofReal t := by rwa [hw]
        have hmB : w ∈ Bᶜ := not_lt.2 h
        simp only [f₂, indicator_of_mem hmB,
          indicator_of_mem (show w ∈ {w : ℂ | ‖f w‖ₑ ≤ ENNReal.ofReal t} from h'), hw]
      · have h' : ¬ ‖f w‖ₑ ≤ ENNReal.ofReal t := by rwa [hw]
        have hnmB : w ∉ Bᶜ := fun h1 => h (not_lt.1 h1)
        simp only [f₂, indicator_of_notMem hnmB,
          indicator_of_notMem (show w ∉ {w : ℂ | ‖f w‖ₑ ≤ ENNReal.ofReal t} from h'),
          eNorm_zero, zero_pow two_ne_zero]
    have hc1 : (ENNReal.ofReal (t / 2))⁻¹ * 72 * ENNReal.ofReal (p * t ^ (p - 1)) =
        ENNReal.ofReal (144 * p * t ^ (p - 2)) := by
      rw [← ENNReal.ofReal_inv_of_pos ht2, ← ENNReal.ofReal_ofNat 72,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h1 : t ^ (p - 1) = t ^ (p - 2) * t := by
        rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add ht, Real.rpow_one]
      rw [h1]; have ht0 : t ≠ 0 := ht.ne'; field_simp; ring
    have hc2 : ((ENNReal.ofReal (t / 2)) ^ 2)⁻¹ * ENNReal.ofReal (p * t ^ (p - 1)) =
        ENNReal.ofReal (4 * p * t ^ (p - 3)) := by
      rw [← ENNReal.ofReal_pow ht2.le 2, ← ENNReal.ofReal_inv_of_pos (pow_pos ht2 2),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h1 : t ^ (p - 1) = t ^ (p - 3) * t ^ 2 := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]
        congr 1; ring
      rw [h1]; have ht0 : t ≠ 0 := ht.ne'; field_simp; ring
    calc volume {z : ℂ | ENNReal.ofReal t < ‖u' z‖ₑ} * ENNReal.ofReal (p * t ^ (p - 1))
        ≤ ((ENNReal.ofReal (t / 2))⁻¹ * (72 * ∫⁻ w, ‖f₁ w‖ₑ) +
            ((ENNReal.ofReal (t / 2)) ^ 2)⁻¹ * ∫⁻ w, ‖f₂ w‖ₑ ^ 2) *
            ENNReal.ofReal (p * t ^ (p - 1)) :=
          mul_le_mul_of_nonneg_right (hvol_le.trans (add_le_add hweak1 hcheb2)) zero_le
      _ = (∫⁻ w, ‖f₁ w‖ₑ) * ((ENNReal.ofReal (t / 2))⁻¹ * 72 * ENNReal.ofReal (p * t ^ (p - 1))) +
          (∫⁻ w, ‖f₂ w‖ₑ ^ 2) *
            (((ENNReal.ofReal (t / 2)) ^ 2)⁻¹ * ENNReal.ofReal (p * t ^ (p - 1))) := by ring
      _ = (∫⁻ w, {w : ℂ | ENNReal.ofReal t < ‖f w‖ₑ}.indicator (fun w => ‖f w‖ₑ) w *
            ENNReal.ofReal (144 * p * t ^ (p - 2))) +
          (∫⁻ w, {w : ℂ | ‖f w‖ₑ ≤ ENNReal.ofReal t}.indicator (fun w => ‖f w‖ₑ ^ 2) w *
            ENNReal.ofReal (4 * p * t ^ (p - 3))) := by
          rw [hc1, hc2, hf₁_eq, hf₂_eq, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have hH1 : Measurable fun z : ℝ × ℝ≥0∞ =>
      {z : ℝ × ℝ≥0∞ | ENNReal.ofReal z.1 < z.2}.indicator (fun z => z.2) z *
        ENNReal.ofReal (144 * p * z.1 ^ (p - 2)) :=
    (measurable_snd.indicator (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst)
      measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_fst.pow_const _)))
  have hH2 : Measurable fun z : ℝ × ℝ≥0∞ =>
      {z : ℝ × ℝ≥0∞ | z.2 ≤ ENNReal.ofReal z.1}.indicator (fun z => z.2 ^ 2) z *
        ENNReal.ofReal (4 * p * z.1 ^ (p - 3)) :=
    ((measurable_snd.pow_const 2).indicator (measurableSet_le measurable_snd
      (ENNReal.measurable_ofReal.comp measurable_fst))).mul
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_fst.pow_const _)))
  have hΦ1 : AEMeasurable (Function.uncurry fun (t : ℝ) (w : ℂ) =>
      {w : ℂ | ENNReal.ofReal t < ‖f w‖ₑ}.indicator (fun w => ‖f w‖ₑ) w *
        ENNReal.ofReal (144 * p * t ^ (p - 2))) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine (hH1.comp_aemeasurable (measurable_fst.aemeasurable.prodMk
      hf1.aestronglyMeasurable.eNorm.comp_snd)).congr (Eventually.of_forall fun ⟨t, w⟩ => ?_)
    simp [Set.indicator_apply]
  have hΦ2 : AEMeasurable (Function.uncurry fun (t : ℝ) (w : ℂ) =>
      {w : ℂ | ‖f w‖ₑ ≤ ENNReal.ofReal t}.indicator (fun w => ‖f w‖ₑ ^ 2) w *
        ENNReal.ofReal (4 * p * t ^ (p - 3))) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine (hH2.comp_aemeasurable (measurable_fst.aemeasurable.prodMk
      hf1.aestronglyMeasurable.eNorm.comp_snd)).congr (Eventually.of_forall fun ⟨t, w⟩ => ?_)
    simp [Set.indicator_apply]
  have hinner1 : ∀ w : ℂ, ∫⁻ t in Ioi (0 : ℝ),
      {w : ℂ | ENNReal.ofReal t < ‖f w‖ₑ}.indicator (fun w => ‖f w‖ₑ) w *
        ENNReal.ofReal (144 * p * t ^ (p - 2)) =
      ENNReal.ofReal (144 * p / (p - 1)) * ‖f w‖ₑ ^ p := by
    intro w
    have hp1' : 0 < p - 1 := by linarith
    have hcongr : ∀ t ∈ Ioi (0 : ℝ),
        {w : ℂ | ENNReal.ofReal t < ‖f w‖ₑ}.indicator (fun w => ‖f w‖ₑ) w *
          ENNReal.ofReal (144 * p * t ^ (p - 2)) =
        (‖f w‖ₑ * ENNReal.ofReal (144 * p / (p - 1))) *
          {t : ℝ | ENNReal.ofReal t < ‖f w‖ₑ}.indicator
            (fun t => ENNReal.ofReal ((p - 1) * t ^ (p - 1 - 1))) t := by
      intro t _
      by_cases h : ENNReal.ofReal t < ‖f w‖ₑ
      · rw [indicator_of_mem (show w ∈ {w : ℂ | ENNReal.ofReal t < ‖f w‖ₑ} from h),
          indicator_of_mem (show t ∈ {t : ℝ | ENNReal.ofReal t < ‖f w‖ₑ} from h),
          mul_assoc ‖f w‖ₑ, ← ENNReal.ofReal_mul (by positivity), show p - 1 - 1 = p - 2 by ring]
        congr 2; have hp1_ne : p - 1 ≠ 0 := hp1'.ne'; field_simp
      · rw [indicator_of_notMem (show w ∉ {w : ℂ | ENNReal.ofReal t < ‖f w‖ₑ} from h),
          indicator_of_notMem (show t ∉ {t : ℝ | ENNReal.ofReal t < ‖f w‖ₑ} from h),
          zero_mul, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_const_mul]
    · rw [← MathlibExt.Analysis.HarmonicAnalysis.DyadicMaximal.rpow_eq_lintegral ‖f w‖ₑ hp1']
      have hpow : ‖f w‖ₑ * ‖f w‖ₑ ^ (p - 1) = ‖f w‖ₑ ^ p := by
        conv_rhs => rw [show p = 1 + (p - 1) by ring]
        rw [ENNReal.rpow_add_of_nonneg 1 (p - 1) zero_le_one hp1'.le, ENNReal.rpow_one]
      rw [mul_right_comm, hpow, mul_comm]
    · exact (ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_id.pow_const _))).indicator
        (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  have hmain_int : ∫⁻ z, ‖u z‖ₑ ^ p ≤
      ENNReal.ofReal (144 * p / (p - 1) + 4 * p / (2 - p)) * ∫⁻ w, ‖f w‖ₑ ^ p := by
    rw [lintegral_congr_ae (hu_ae.mono fun z hz => by rw [hz])]
    calc ∫⁻ z, ‖u' z‖ₑ ^ p
        = ∫⁻ t in Ioi (0 : ℝ), volume {z : ℂ | ENNReal.ofReal t < ‖u' z‖ₑ} *
            ENNReal.ofReal (p * t ^ (p - 1)) :=
          lintegral_rpow_eq_lintegral_volume_mul_complex hu'_meas hp0
      _ ≤ ∫⁻ t in Ioi (0 : ℝ),
            ((∫⁻ w, {w : ℂ | ENNReal.ofReal t < ‖f w‖ₑ}.indicator (fun w => ‖f w‖ₑ) w *
              ENNReal.ofReal (144 * p * t ^ (p - 2))) +
            (∫⁻ w, {w : ℂ | ‖f w‖ₑ ≤ ENNReal.ofReal t}.indicator (fun w => ‖f w‖ₑ ^ 2) w *
              ENNReal.ofReal (4 * p * t ^ (p - 3)))) :=
          setLIntegral_mono' measurableSet_Ioi hstep
      _ = (∫⁻ t in Ioi (0 : ℝ), ∫⁻ w,
            {w : ℂ | ENNReal.ofReal t < ‖f w‖ₑ}.indicator (fun w => ‖f w‖ₑ) w *
              ENNReal.ofReal (144 * p * t ^ (p - 2))) +
          (∫⁻ t in Ioi (0 : ℝ), ∫⁻ w,
            {w : ℂ | ‖f w‖ₑ ≤ ENNReal.ofReal t}.indicator (fun w => ‖f w‖ₑ ^ 2) w *
              ENNReal.ofReal (4 * p * t ^ (p - 3))) :=
          lintegral_add_left' (AEMeasurable.lintegral_prod_right' hΦ1) _
      _ = (∫⁻ w, ∫⁻ t in Ioi (0 : ℝ),
            {w : ℂ | ENNReal.ofReal t < ‖f w‖ₑ}.indicator (fun w => ‖f w‖ₑ) w *
              ENNReal.ofReal (144 * p * t ^ (p - 2))) +
          (∫⁻ w, ∫⁻ t in Ioi (0 : ℝ),
            {w : ℂ | ‖f w‖ₑ ≤ ENNReal.ofReal t}.indicator (fun w => ‖f w‖ₑ ^ 2) w *
              ENNReal.ofReal (4 * p * t ^ (p - 3))) := by
          rw [lintegral_lintegral_swap hΦ1, lintegral_lintegral_swap hΦ2]
      _ ≤ (∫⁻ w, ENNReal.ofReal (144 * p / (p - 1)) * ‖f w‖ₑ ^ p) +
          (∫⁻ w, ENNReal.ofReal (4 * p / (2 - p)) * ‖f w‖ₑ ^ p) := by
          refine add_le_add (le_of_eq (lintegral_congr hinner1)) (lintegral_mono fun w => ?_)
          refine le_of_eq_of_le ?_ (lintegral_Ioi_rpow_tail ‖f w‖ₑ hp1 hp2)
          refine lintegral_congr fun t => ?_
          simp [Set.indicator_apply]
      _ = ENNReal.ofReal (144 * p / (p - 1) + 4 * p / (2 - p)) * ∫⁻ w, ‖f w‖ₑ ^ p := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← add_mul,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      (Lp.aestronglyMeasurable _),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hf1.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  calc (∫⁻ z, ‖u z‖ₑ ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal (144 * p / (p - 1) + 4 * p / (2 - p)) * ∫⁻ w, ‖f w‖ₑ ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hmain_int (by positivity)
    _ = ENNReal.ofReal ((144 * p / (p - 1) + 4 * p / (2 - p)) ^ (1 / p)) *
          (∫⁻ w, ‖f w‖ₑ ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]

private theorem eLpNorm_beurlingL2_le_of_two_lt {p : ℝ} (hp : 2 < p)
    {f : ℂ → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    eLpNorm (beurlingL2 (hf2.toLp f) : ℂ → ℂ) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal
        ((144 * (p / (p - 1)) / (p / (p - 1) - 1) + 4 * (p / (p - 1)) / (2 - p / (p - 1))) ^
          (1 / (p / (p - 1)))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  set q : ℝ := p / (p - 1) with hqdef
  have hq1 : 1 < q := by rw [hqdef, one_lt_div (by linarith)]; linarith
  have hq2 : q < 2 := by rw [hqdef, div_lt_iff₀ (by linarith)]; linarith
  have hq0 : 0 < q := by linarith
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  set Cq : ℝ := (144 * q / (q - 1) + 4 * q / (2 - q)) ^ (1 / q) with hCqdef
  have hCq_nonneg : 0 ≤ Cq := Real.rpow_nonneg (by positivity) _
  set u : ℂ → ℂ := (beurlingL2 (hf2.toLp f) : ℂ → ℂ) with hudef
  set u' : ℂ → ℂ := (Lp.aestronglyMeasurable _).mk u with hu'def
  have hu_ae : u =ᵐ[volume] u' := (Lp.aestronglyMeasurable _).ae_eq_mk
  have hu'_meas : Measurable u' := (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable
  let E : ℕ → Set ℂ := fun n =>
    Metric.closedBall (0 : ℂ) ((n : ℝ) + 1) ∩ {z : ℂ | ‖u' z‖ ≤ (n : ℝ) + 1}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n =>
    Metric.isClosed_closedBall.measurableSet.inter
      (measurableSet_le hu'_meas.norm measurable_const)
  have hE_vol : ∀ n, volume (E n) < ∞ := fun n => by
    refine (measure_mono inter_subset_left).trans_lt ?_
    rw [volume_closedBall_complex]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top
  have hbound_n : ∀ n : ℕ,
      (∫⁻ z in E n, ‖u' z‖ₑ ^ p) ^ (1 / p) ≤
        ENNReal.ofReal Cq * eLpNorm f (ENNReal.ofReal p) volume := by
    intro n
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    let h : ℂ → ℂ := (E n).indicator fun z => ((‖u' z‖ ^ (p - 2) : ℝ) : ℂ) * starRingEnd ℂ (u' z)
    have hh_meas : Measurable h :=
      ((Complex.continuous_ofReal.measurable.comp (hu'_meas.norm.pow_const (p - 2))).mul
        (Complex.continuous_conj.measurable.comp hu'_meas)).indicator (hE_meas n)
    have hh_norm : ∀ z, ‖h z‖ = (E n).indicator (fun z => ‖u' z‖ ^ (p - 1)) z := by
      intro z
      by_cases hz : z ∈ E n
      · simp only [h, indicator_of_mem hz]
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), RCLike.norm_conj]
        by_cases hu0 : ‖u' z‖ = 0
        · rw [hu0, mul_zero, Real.zero_rpow (by linarith)]
        · have hpos : 0 < ‖u' z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
          rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
      · simp [h, hz]
    have hh_bdd : ∀ z, ‖h z‖ ≤ (E n).indicator (fun _ => R ^ (p - 1)) z := by
      intro z
      rw [hh_norm z]
      by_cases hz : z ∈ E n
      · rw [indicator_of_mem hz, indicator_of_mem hz]
        exact Real.rpow_le_rpow (norm_nonneg _) hz.2 (by linarith)
      · simp [hz]
    have hh1 : Integrable h volume := by
      refine ((integrable_indicator_iff (hE_meas n)).2
        (integrableOn_const (C := R ^ (p - 1)) (hs := (hE_vol n).ne))).mono'
          hh_meas.aestronglyMeasurable (Eventually.of_forall hh_bdd)
    have hh2 : MemLp h 2 volume := by
      refine (memLp_indicator_const 2 (hE_meas n).nullMeasurableSet (R ^ (p - 1))
        (Or.inr (hE_vol n).ne)).mono' hh_meas.aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      refine (hh_bdd z).trans (le_of_eq ?_)
      by_cases hz : z ∈ E n
      · simp [hz]
      · simp [hz]
    set I : ℝ≥0∞ := ∫⁻ z in E n, ‖u' z‖ₑ ^ p with hIdef
    have hI_fin : I ≠ ∞ := by
      have hle : I ≤ ∫⁻ _ in E n, ENNReal.ofReal (R ^ p) := by
        refine setLIntegral_mono' (hE_meas n) fun z hz => ?_
        rw [eNorm_eq_ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hz.2 hp0.le)
      rw [setLIntegral_const] at hle
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hE_vol n).ne) hle
    rcases eq_or_ne I 0 with hI0 | hI0
    · rw [hI0, ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
    have hhq : eLpNorm h (ENNReal.ofReal q) volume = I ^ (1 / q) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
        ENNReal.ofReal_ne_top hh_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
      congr 1
      rw [hIdef, ← lintegral_indicator (hE_meas n)]
      refine lintegral_congr fun z => ?_
      rw [eNorm_eq_ofReal_norm, hh_norm z]
      by_cases hz : z ∈ E n
      · rw [indicator_of_mem hz, indicator_of_mem hz, eNorm_eq_ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq0.le,
          ← Real.rpow_mul (norm_nonneg _), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
        congr 2
        rw [hqdef]; field_simp
      · simp [hz, ENNReal.zero_rpow_of_pos hq0]
    have hprod_eq : ∀ z, u' z * h z = (((E n).indicator (fun z => ‖u' z‖ ^ p) z : ℝ) : ℂ) := by
      intro z
      by_cases hz : z ∈ E n
      · simp only [h, indicator_of_mem hz]
        have hconj : u' z * starRingEnd ℂ (u' z) = ((‖u' z‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj', Complex.ofReal_pow]
        calc u' z * (((‖u' z‖ ^ (p - 2) : ℝ) : ℂ) * starRingEnd ℂ (u' z))
            = ((‖u' z‖ ^ (p - 2) : ℝ) : ℂ) * (u' z * starRingEnd ℂ (u' z)) := by ring
          _ = ((‖u' z‖ ^ (p - 2) * ‖u' z‖ ^ 2 : ℝ) : ℂ) := by rw [hconj, Complex.ofReal_mul]
          _ = ((‖u' z‖ ^ p : ℝ) : ℂ) := by
              congr 1
              by_cases hu0 : ‖u' z‖ = 0
              · rw [hu0, zero_pow two_ne_zero, mul_zero, Real.zero_rpow hp0.ne']
              · have hpos : 0 < ‖u' z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
                rw [← Real.rpow_natCast ‖u' z‖ 2, ← Real.rpow_add hpos]
                congr 1; ring
      · simp [h, hz]
    have hint_up : IntegrableOn (fun z => ‖u' z‖ ^ p) (E n) volume := by
      refine (integrableOn_const (C := R ^ p) (hs := (hE_vol n).ne)).mono'
        (hu'_meas.norm.pow_const p).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (hE_meas n)] with z hz
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) hz.2 hp0.le
    have hI_eq_int : I = ‖∫ z, u z * h z‖ₑ := by
      have hcongr : ∫ z, u z * h z = ((∫ z in E n, ‖u' z‖ ^ p : ℝ) : ℂ) := by
        calc ∫ z, u z * h z = ∫ z, u' z * h z :=
              integral_congr_ae (hu_ae.mono fun z hz => by dsimp only; rw [hz])
          _ = ∫ z, (((E n).indicator (fun z => ‖u' z‖ ^ p) z : ℝ) : ℂ) :=
              integral_congr_ae (Eventually.of_forall hprod_eq)
          _ = ((∫ z, (E n).indicator (fun z => ‖u' z‖ ^ p) z : ℝ) : ℂ) := integral_ofReal
          _ = ((∫ z in E n, ‖u' z‖ ^ p : ℝ) : ℂ) := by
              rw [integral_indicator (hE_meas n)]
      rw [hcongr, eNorm_eq_ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (setIntegral_nonneg (hE_meas n) fun z _ =>
          Real.rpow_nonneg (norm_nonneg _) _),
        ofReal_integral_eq_lintegral_ofReal hint_up
          (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)]
      refine setLIntegral_congr_fun (hE_meas n) fun z _ => ?_
      rw [eNorm_eq_ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    have hdual : ∫ z, u z * h z = ∫ z, f z * (beurlingL2 (hh2.toLp h) : ℂ → ℂ) z := by
      have h1 : ∫ z, u z * h z = ∫ z, u z * (hh2.toLp h : ℂ → ℂ) z :=
        integral_congr_ae (hh2.coeFn_toLp.mono fun z hz => by dsimp only; rw [hz])
      have h2 : ∫ z, (hf2.toLp f : ℂ → ℂ) z * (beurlingL2 (hh2.toLp h) : ℂ → ℂ) z =
          ∫ z, f z * (beurlingL2 (hh2.toLp h) : ℂ → ℂ) z :=
        integral_congr_ae (hf2.coeFn_toLp.mono fun z hz => by dsimp only; rw [hz])
      rw [h1, hudef, integral_beurlingL2_mul_eq (hf2.toLp f) (hh2.toLp h), h2]
    have hmain : I ≤ ENNReal.ofReal Cq * eLpNorm f (ENNReal.ofReal p) volume * I ^ (1 / q) := by
      calc I = ‖∫ z, f z * (beurlingL2 (hh2.toLp h) : ℂ → ℂ) z‖ₑ := by rw [hI_eq_int, hdual]
        _ ≤ ∫⁻ z, ‖f z * (beurlingL2 (hh2.toLp h) : ℂ → ℂ) z‖ₑ :=
            eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ z, ‖f z‖ₑ * ‖(beurlingL2 (hh2.toLp h) : ℂ → ℂ) z‖ₑ := by
            refine lintegral_congr fun z => ?_
            rw [eNorm_eq_ofReal_norm, eNorm_eq_ofReal_norm, eNorm_eq_ofReal_norm, norm_mul,
              ENNReal.ofReal_mul (norm_nonneg _)]
        _ ≤ (∫⁻ z, ‖f z‖ₑ ^ p) ^ (1 / p) *
              (∫⁻ z, ‖(beurlingL2 (hh2.toLp h) : ℂ → ℂ) z‖ₑ ^ q) ^ (1 / q) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf1.aestronglyMeasurable.eNorm
              (Lp.aestronglyMeasurable _).eNorm
        _ = eLpNorm f (ENNReal.ofReal p) volume *
              eLpNorm (beurlingL2 (hh2.toLp h) : ℂ → ℂ) (ENNReal.ofReal q) volume := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
                ENNReal.ofReal_ne_top hf1.aestronglyMeasurable,
              eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
                ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable _),
              ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hq0.le]
        _ ≤ eLpNorm f (ENNReal.ofReal p) volume *
              (ENNReal.ofReal Cq * eLpNorm h (ENNReal.ofReal q) volume) :=
            mul_le_mul_of_nonneg_left (eLpNorm_beurlingL2_le_of_lt_two hq1 hq2 hh1 hh2) zero_le
        _ = ENNReal.ofReal Cq * eLpNorm f (ENNReal.ofReal p) volume * I ^ (1 / q) := by
            rw [hhq]; ring
    have hsum : 1 / p + 1 / q = 1 := by rw [hqdef]; field_simp; ring
    have hsplit : I = I ^ (1 / p) * I ^ (1 / q) := by
      rw [← ENNReal.rpow_add _ _ hI0 hI_fin, hsum, ENNReal.rpow_one]
    have hIq0 : I ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hI0) hI_fin).ne'
    have hIqt : I ^ (1 / q) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hI_fin
    rw [← ENNReal.mul_le_mul_iff_left hIq0 hIqt, ← hsplit]
    exact hmain
  have hmono : Monotone fun n : ℕ => (E n).indicator (fun z => ‖u' z‖ₑ ^ p) := by
    intro m n hmn z
    dsimp only
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by gcongr
    by_cases hm : z ∈ E m
    · have hn : z ∈ E n :=
        ⟨Metric.closedBall_subset_closedBall hmn' hm.1, hm.2.trans hmn'⟩
      rw [indicator_of_mem hm, indicator_of_mem hn]
    · rw [indicator_of_notMem hm]; exact zero_le
  have hsup : (⨆ n : ℕ, (E n).indicator (fun z => ‖u' z‖ₑ ^ p)) = fun z => ‖u' z‖ₑ ^ p := by
    ext z
    rw [iSup_apply]
    refine le_antisymm (iSup_le fun n => ?_) ?_
    · by_cases hz : z ∈ E n
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz]; exact zero_le
    · obtain ⟨n, hn⟩ := exists_nat_ge (max ‖z‖ ‖u' z‖)
      have hz : z ∈ E n := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right]
          exact (le_max_left _ _).trans (hn.trans (by linarith))
        · exact (le_max_right _ _).trans (hn.trans (by linarith))
      exact le_of_eq_of_le (indicator_of_mem hz (fun z => ‖u' z‖ₑ ^ p)).symm
        (le_iSup (fun n => (E n).indicator (fun z => ‖u' z‖ₑ ^ p) z) n)
  have hMCT : ∫⁻ z, ‖u' z‖ₑ ^ p = ⨆ n : ℕ, ∫⁻ z in E n, ‖u' z‖ₑ ^ p := by
    have heq : ∫⁻ z, ‖u' z‖ₑ ^ p = ∫⁻ z, ⨆ n : ℕ, (E n).indicator (fun z => ‖u' z‖ₑ ^ p) z := by
      refine lintegral_congr fun z => ?_
      have hz := congrFun hsup z
      rw [iSup_apply] at hz
      exact hz.symm
    rw [heq, lintegral_iSup (fun n => (hu'_meas.eNorm.pow_const p).indicator (hE_meas n)) hmono]
    congr 1; ext n; exact lintegral_indicator (hE_meas n) _
  have hcongr_u : ∫⁻ z, ‖(beurlingL2 (hf2.toLp f) : ℂ → ℂ) z‖ₑ ^ p = ∫⁻ z, ‖u' z‖ₑ ^ p :=
    lintegral_congr_ae (hu_ae.mono fun z hz => congrArg (fun c : ℂ => ‖c‖ₑ ^ p) hz)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
    ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable (beurlingL2 (hf2.toLp f))),
    ENNReal.toReal_ofReal hp0.le, hcongr_u, hMCT]
  set M := ENNReal.ofReal Cq * eLpNorm f (ENNReal.ofReal p) volume
  have hsup_le : (⨆ n : ℕ, ∫⁻ z in E n, ‖u' z‖ₑ ^ p) ≤ M ^ p := by
    refine iSup_le fun n => ?_
    have hpow := ENNReal.rpow_le_rpow (hbound_n n) hp0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
  calc (⨆ n : ℕ, ∫⁻ z in E n, ‖u' z‖ₑ ^ p) ^ (1 / p)
      ≤ (M ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hsup_le (by positivity)
    _ = M := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

private noncomputable def beurlingLpConst (p : ℝ) : ℝ :=
  if p < 2 then (144 * p / (p - 1) + 4 * p / (2 - p)) ^ (1 / p)
  else if p = 2 then 1
  else (144 * (p / (p - 1)) / (p / (p - 1) - 1) + 4 * (p / (p - 1)) / (2 - p / (p - 1))) ^
    (1 / (p / (p - 1)))

private lemma beurlingLpConst_nonneg {p : ℝ} (hp : 1 < p) : 0 ≤ beurlingLpConst p := by
  unfold beurlingLpConst
  split_ifs with h1 h2
  · exact Real.rpow_nonneg (by positivity) _
  · norm_num
  · have hq1 : 1 < p / (p - 1) := by rw [one_lt_div (by linarith)]; linarith
    have hq2 : p / (p - 1) < 2 := by
      have hp2 : 2 < p := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)
      rw [div_lt_iff₀ (by linarith)]; linarith
    exact Real.rpow_nonneg (by positivity) _

private theorem eLpNorm_beurlingL2_le_all {p : ℝ} (hp : 1 < p) {f : ℂ → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    eLpNorm (beurlingL2 (hf2.toLp f) : ℂ → ℂ) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (beurlingLpConst p) * eLpNorm f (ENNReal.ofReal p) volume := by
  unfold beurlingLpConst
  split_ifs with h1 h2
  · exact eLpNorm_beurlingL2_le_of_lt_two hp h1 hf1 hf2
  · subst h2
    rw [ENNReal.ofReal_ofNat, ENNReal.ofReal_one, one_mul]
    have h1 : ‖beurlingL2 (hf2.toLp f)‖ = ‖hf2.toLp f‖ := beurlingL2.norm_map _
    rw [Lp.norm_def, Lp.norm_def] at h1
    have h2 := congrArg ENNReal.ofReal h1
    rw [ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)] at h2
    exact le_of_eq (h2.trans (eLpNorm_congr_ae hf2.coeFn_toLp))
  · exact eLpNorm_beurlingL2_le_of_two_lt (lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)) hf1 hf2

private lemma fact_one_le_ofReal {p : ℝ} (hp : 1 < p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩

private lemma memLp_beurlingL2_schwartz {p : ℝ} (hp : 1 < p) (φ : 𝓢(ℂ, ℂ)) :
    MemLp (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) (ENNReal.ofReal p) volume := by
  have htoLp : φ.toLp 2 volume = (φ.memLp 2 volume).toLp φ := by
    apply Lp.ext
    exact (SchwartzMap.coeFn_toLp φ 2 volume).trans (φ.memLp 2 volume).coeFn_toLp.symm
  rw [MemLp, htoLp]
  exact (eLpNorm_beurlingL2_le_all hp φ.integrable (φ.memLp 2 volume)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (φ.memLp (ENNReal.ofReal p) volume).eLpNorm_lt_top)

private noncomputable def beurlingSchwartzToLp (p : ℝ) (hp : 1 < p) :
    letI := fact_one_le_ofReal hp
    𝓢(ℂ, ℂ) →ₗ[ℂ] Lp (α := ℂ) ℂ (ENNReal.ofReal p) volume := by
  letI := fact_one_le_ofReal hp
  refine
    { toFun := fun φ => (memLp_beurlingL2_schwartz hp φ).toLp (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ)
      map_add' := fun φ ψ => by
        apply Lp.ext
        filter_upwards [(memLp_beurlingL2_schwartz hp (φ + ψ)).coeFn_toLp,
          Lp.coeFn_add ((memLp_beurlingL2_schwartz hp φ).toLp _)
            ((memLp_beurlingL2_schwartz hp ψ).toLp _),
          (memLp_beurlingL2_schwartz hp φ).coeFn_toLp,
          (memLp_beurlingL2_schwartz hp ψ).coeFn_toLp,
          Lp.coeFn_add (beurlingL2 (φ.toLp 2 volume)) (beurlingL2 (ψ.toLp 2 volume))] with
          z h1 h2 h3 h4 h5
        have hadd : (φ + ψ).toLp 2 volume = φ.toLp 2 volume + ψ.toLp 2 volume := by
          apply Lp.ext
          filter_upwards [SchwartzMap.coeFn_toLp (φ + ψ) 2 volume,
            Lp.coeFn_add (φ.toLp 2 volume) (ψ.toLp 2 volume),
            SchwartzMap.coeFn_toLp φ 2 volume, SchwartzMap.coeFn_toLp ψ 2 volume] with w w1 w2 w3 w4
          simp only [Pi.add_apply] at w2; rw [w1, w2, w3, w4]; rfl
        have hmap : beurlingL2 ((φ + ψ).toLp 2 volume) =
            beurlingL2 (φ.toLp 2 volume) + beurlingL2 (ψ.toLp 2 volume) := by
          rw [hadd, map_add]
        simp only [Pi.add_apply] at h2 h5
        rw [h1, h2, h3, h4, hmap, h5]
      map_smul' := fun c φ => by
        apply Lp.ext
        filter_upwards [(memLp_beurlingL2_schwartz hp (c • φ)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_beurlingL2_schwartz hp φ).toLp _),
          (memLp_beurlingL2_schwartz hp φ).coeFn_toLp,
          Lp.coeFn_smul c (beurlingL2 (φ.toLp 2 volume))] with z h1 h2 h3 h4
        have hsmul : (c • φ).toLp 2 volume = c • φ.toLp 2 volume := by
          apply Lp.ext
          filter_upwards [SchwartzMap.coeFn_toLp (c • φ) 2 volume,
            Lp.coeFn_smul c (φ.toLp 2 volume), SchwartzMap.coeFn_toLp φ 2 volume] with w w1 w2 w3
          simp only [Pi.smul_apply] at w2; rw [w1, w2, w3]; rfl
        have hmap : beurlingL2 ((c • φ).toLp 2 volume) = c • beurlingL2 (φ.toLp 2 volume) := by
          rw [hsmul, map_smul]
        simp only [RingHom.id_apply, Pi.smul_apply] at h2 h4 ⊢
        rw [h1, h2, h3, hmap, h4] }

private noncomputable def beurlingLp (p : ℝ) (hp : 1 < p) :
    letI := fact_one_le_ofReal hp
    Lp (α := ℂ) ℂ (ENNReal.ofReal p) volume →L[ℂ] Lp (α := ℂ) ℂ (ENNReal.ofReal p) volume := by
  letI := fact_one_le_ofReal hp
  exact (beurlingSchwartzToLp p hp).extendOfNorm
    (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) volume).toLinearMap

private lemma norm_beurlingSchwartzToLp_le {p : ℝ} (hp : 1 < p) (φ : 𝓢(ℂ, ℂ)) :
    letI := fact_one_le_ofReal hp
    ‖beurlingSchwartzToLp p hp φ‖ ≤
      beurlingLpConst p * ‖SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) volume φ‖ := by
  let := fact_one_le_ofReal hp
  have htoLp : φ.toLp 2 volume = (φ.memLp 2 volume).toLp φ := by
    apply Lp.ext
    exact (SchwartzMap.coeFn_toLp φ 2 volume).trans (φ.memLp 2 volume).coeFn_toLp.symm
  have hbound := eLpNorm_beurlingL2_le_all hp φ.integrable (φ.memLp 2 volume)
  have h1 : eLpNorm (beurlingSchwartzToLp p hp φ : ℂ → ℂ) (ENNReal.ofReal p) volume =
      eLpNorm (beurlingL2 ((φ.memLp 2 volume).toLp φ) : ℂ → ℂ) (ENNReal.ofReal p) volume := by
    rw [← htoLp]
    exact eLpNorm_congr_ae (memLp_beurlingL2_schwartz hp φ).coeFn_toLp
  have h2 : eLpNorm (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) volume φ : ℂ → ℂ)
      (ENNReal.ofReal p) volume = eLpNorm (φ : ℂ → ℂ) (ENNReal.ofReal p) volume :=
    eLpNorm_congr_ae (SchwartzMap.coeFn_toLp φ (ENNReal.ofReal p) volume)
  rw [Lp.norm_def, Lp.norm_def, h1, h2]
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (φ.memLp (ENNReal.ofReal p) volume).eLpNorm_lt_top.ne)
    hbound
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (beurlingLpConst_nonneg hp)] at htoReal

private lemma beurlingLp_schwartz {p : ℝ} (hp : 1 < p) (φ : 𝓢(ℂ, ℂ)) :
    letI := fact_one_le_ofReal hp
    (beurlingLp p hp (φ.toLp (ENNReal.ofReal p) volume) : ℂ → ℂ) =ᵐ[volume]
      (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) := by
  let := fact_one_le_ofReal hp
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) volume).toLinearMap :=
    SchwartzMap.denseRange_toLpCLM (E := ℂ) (F := ℂ) (μ := volume) (p := ENNReal.ofReal p)
      ENNReal.ofReal_ne_top
  have heq : beurlingLp p hp (φ.toLp (ENNReal.ofReal p) volume) = beurlingSchwartzToLp p hp φ :=
    LinearMap.extendOfNorm_eq hdense ⟨beurlingLpConst p, norm_beurlingSchwartzToLp_le hp⟩ φ
  rw [heq]
  exact (memLp_beurlingL2_schwartz hp φ).coeFn_toLp

private lemma norm_beurlingLp_le {p : ℝ} (hp : 1 < p) :
    letI := fact_one_le_ofReal hp
    ∀ u : Lp (α := ℂ) ℂ (ENNReal.ofReal p) volume,
      ‖beurlingLp p hp u‖ ≤ beurlingLpConst p * ‖u‖ := by
  let := fact_one_le_ofReal hp
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) volume).toLinearMap :=
    SchwartzMap.denseRange_toLpCLM (E := ℂ) (F := ℂ) (μ := volume) (p := ENNReal.ofReal p)
      ENNReal.ofReal_ne_top
  exact LinearMap.norm_extendOfNorm_apply_le hdense (beurlingLpConst p)
    (norm_beurlingSchwartzToLp_le hp)

private lemma eLpNorm_beurlingLp_le {p : ℝ} (hp : 1 < p) :
    letI := fact_one_le_ofReal hp
    ∀ u : Lp (α := ℂ) ℂ (ENNReal.ofReal p) volume,
      eLpNorm (beurlingLp p hp u : ℂ → ℂ) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (beurlingLpConst p) * eLpNorm (u : ℂ → ℂ) (ENNReal.ofReal p) volume := by
  let := fact_one_le_ofReal hp
  intro u
  have h := norm_beurlingLp_le hp u
  rw [Lp.norm_def, Lp.norm_def] at h
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
    ENNReal.ofReal_mul (beurlingLpConst_nonneg hp),
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)] at h'
  exact h'

private lemma beurlingLpConst_pos {p : ℝ} (hp : 1 < p) : 0 < beurlingLpConst p := by
  unfold beurlingLpConst
  split_ifs with h1 h2
  · exact Real.rpow_pos_of_pos (by positivity) _
  · norm_num
  · have hq1 : 1 < p / (p - 1) := by rw [one_lt_div (by linarith)]; linarith
    have hq2 : p / (p - 1) < 2 := by
      have hp2 : 2 < p := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)
      rw [div_lt_iff₀ (by linarith)]; linarith
    exact Real.rpow_pos_of_pos (by positivity) _

/-! #### Cotlar's inequality, maximal truncated operator, and a.e. principal-value convergence -/

private theorem cotlar_schwartz (φ : 𝓢(ℂ, ℂ)) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖beurlingTrunc ε φ z‖ₑ ≤
      4768 * hlMaximal φ z + 4 * hlMaximal (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z := by
  set M₁ : ℝ≥0∞ := hlMaximal φ z with hM₁def
  set M₂ : ℝ≥0∞ := hlMaximal (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z with hM₂def
  rcases eq_or_ne M₁ ∞ with hM₁top | hM₁fin
  · rw [hM₁top, ENNReal.mul_top (by norm_num), top_add]; exact le_top
  rcases eq_or_ne M₂ ∞ with hM₂top | hM₂fin
  · rw [hM₂top, ENNReal.mul_top (by norm_num), add_top]; exact le_top
  set Bε : Set ℂ := Metric.closedBall z ε with hBεdef
  have hBε_meas : MeasurableSet Bε := Metric.isClosed_closedBall.measurableSet
  set φ₁ : ℂ → ℂ := Bε.indicator φ
  set φ₂ : ℂ → ℂ := Bεᶜ.indicator φ
  have hφ₁_1 : Integrable φ₁ volume := φ.integrable.indicator hBε_meas
  have hφ₁_2 : MemLp φ₁ 2 volume := (φ.memLp 2 volume).indicator hBε_meas.nullMeasurableSet
  have hφ₂_1 : Integrable φ₂ volume := φ.integrable.indicator hBε_meas.compl
  have hφ₂_2 : MemLp φ₂ 2 volume := (φ.memLp 2 volume).indicator hBε_meas.compl.nullMeasurableSet
  set D : Set ℂ := Metric.ball z (ε / 2) with hDdef
  have hD_meas : MeasurableSet D := Metric.isOpen_ball.measurableSet
  have hD_pos : 0 < volume D := volume_ball_complex_pos (half_pos hε)
  have hD_ne_top : volume D ≠ ∞ := volume_ball_complex_ne_top z (ε / 2)
  have hBεc_eq : Bεᶜ = {w : ℂ | ε < ‖w - z‖} := by
    ext w; simp [hBεdef, Metric.mem_closedBall, dist_eq_norm]
  have hφ₂_vanish : ∀ x ∈ D, ∀ w : ℂ, ‖w - x‖ ≤ ε / 2 → φ₂ w = 0 := by
    intro x hx w hwx
    refine indicator_of_notMem (fun hw => ?_) _
    rw [hBεc_eq, mem_ofPred_eq] at hw
    rw [hDdef, Metric.mem_ball, dist_eq_norm] at hx
    have htri : ‖w - z‖ ≤ ‖w - x‖ + ‖x - z‖ := by
      calc ‖w - z‖ = ‖(w - x) + (x - z)‖ := by ring_nf
        _ ≤ ‖w - x‖ + ‖x - z‖ := norm_add_le _ _
    linarith
  have hφ₂_ae : ∀ᵐ x ∂(volume.restrict D),
      (beurlingL2 (hφ₂_2.toLp φ₂) : ℂ → ℂ) x = beurlingTrunc (ε / 2) φ₂ x :=
    beurlingL2_ae_eq_beurlingTrunc_on_disjoint hφ₂_2 hD_meas (half_pos hε) hφ₂_vanish
  have hdiff_le : ∀ x ∈ D, ‖beurlingTrunc ε φ z - beurlingTrunc (ε / 2) φ₂ x‖ₑ ≤ 160 * M₁ := by
    intro x hx
    rw [hDdef, Metric.mem_ball, dist_eq_norm] at hx
    have htrunc2 : beurlingTrunc (ε / 2) φ₂ x =
        -(1 / (Real.pi : ℂ)) * ∫ w in {w : ℂ | ε < ‖w - z‖}, φ w / (x - w) ^ 2 := by
      rw [beurlingTrunc]
      congr 1
      rw [← integral_indicator (measurableSet_gt_norm_sub x (ε / 2)),
        ← integral_indicator (measurableSet_gt_norm_sub z ε)]
      congr 1; ext w
      by_cases hwz : ε < ‖w - z‖
      · have hwx : ε / 2 < ‖w - x‖ := by
          have htri : ‖w - z‖ ≤ ‖w - x‖ + ‖x - z‖ := by
            calc ‖w - z‖ = ‖(w - x) + (x - z)‖ := by ring_nf
              _ ≤ ‖w - x‖ + ‖x - z‖ := norm_add_le _ _
          linarith
        have hwB : w ∈ Bεᶜ := by rwa [hBεc_eq]
        rw [indicator_of_mem (show w ∈ {w : ℂ | ε / 2 < ‖w - x‖} from hwx),
          indicator_of_mem (show w ∈ {w : ℂ | ε < ‖w - z‖} from hwz)]
        simp only [φ₂, indicator_of_mem hwB]
      · have hwB : w ∉ Bεᶜ := by rwa [hBεc_eq]
        by_cases hwx : ε / 2 < ‖w - x‖
        · rw [indicator_of_mem (show w ∈ {w : ℂ | ε / 2 < ‖w - x‖} from hwx),
            indicator_of_notMem (show w ∉ {w : ℂ | ε < ‖w - z‖} from hwz)]
          simp only [φ₂, indicator_of_notMem hwB, zero_div]
        · rw [indicator_of_notMem (show w ∉ {w : ℂ | ε / 2 < ‖w - x‖} from hwx),
            indicator_of_notMem (show w ∉ {w : ℂ | ε < ‖w - z‖} from hwz)]
    have hint_z : IntegrableOn (fun w : ℂ => φ w / (z - w) ^ 2) {w : ℂ | ε < ‖w - z‖} volume :=
      integrableOn_beurlingTrunc_of_memLp (p := 2) (by norm_num)
        (by simpa using φ.memLp 2 volume) hε z
    have hint_x : IntegrableOn (fun w : ℂ => φ w / (x - w) ^ 2) {w : ℂ | ε < ‖w - z‖} volume := by
      have hdom : IntegrableOn (fun w : ℂ => (ε / 2) ^ (-2 : ℝ) * ‖φ w‖)
          {w : ℂ | ε < ‖w - z‖} volume := φ.integrable.norm.integrableOn.const_mul _
      refine hdom.mono' ?_ ?_
      · have hrew : (fun w : ℂ => φ w / (x - w) ^ 2) = fun w => φ w * ((x - w) ^ 2)⁻¹ := by
          ext w; rw [div_eq_mul_inv]
        rw [hrew]
        exact φ.continuous.aestronglyMeasurable.restrict.mul
          (((continuous_const.sub continuous_id).pow 2).measurable.inv.aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem (measurableSet_gt_norm_sub z ε)] with w hw
        have hwx : ε / 2 ≤ ‖x - w‖ := by
          have htri : ‖w - z‖ ≤ ‖x - w‖ + ‖x - z‖ := by
            calc ‖w - z‖ = ‖(w - x) + (x - z)‖ := by ring_nf
              _ ≤ ‖w - x‖ + ‖x - z‖ := norm_add_le _ _
              _ = ‖x - w‖ + ‖x - z‖ := by rw [norm_sub_rev]
          linarith
        rw [norm_div, norm_pow, div_eq_mul_inv, mul_comm, Real.rpow_neg (by positivity),
          Real.rpow_two]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (pow_pos (half_pos hε) 2) (pow_le_pow_left₀ (half_pos hε).le hwx 2))
          (norm_nonneg _)
    have hdiff_eq : beurlingTrunc ε φ z - beurlingTrunc (ε / 2) φ₂ x =
        -(1 / (Real.pi : ℂ)) *
          ∫ w in {w : ℂ | ε < ‖w - z‖}, φ w * (1 / (z - w) ^ 2 - 1 / (x - w) ^ 2) := by
      rw [beurlingTrunc, htrunc2, ← mul_sub, ← integral_sub hint_z hint_x]
      congr 1
      refine setIntegral_congr_fun (measurableSet_gt_norm_sub z ε) fun w _ => by ring
    have hker : ∀ w ∈ {w : ℂ | ε < ‖w - z‖},
        ‖1 / (z - w) ^ 2 - 1 / (x - w) ^ 2‖ ≤ 5 * ε * ‖w - z‖ ^ (-3 : ℝ) := by
      intro w hw
      have hwz : ε < ‖w - z‖ := hw
      have hzw_pos : 0 < ‖w - z‖ := hε.trans hwz
      have hxw_lo : ‖w - z‖ / 2 ≤ ‖x - w‖ := by
        have htri : ‖w - z‖ ≤ ‖x - w‖ + ‖x - z‖ := by
          calc ‖w - z‖ = ‖(w - x) + (x - z)‖ := by ring_nf
            _ ≤ ‖w - x‖ + ‖x - z‖ := norm_add_le _ _
            _ = ‖x - w‖ + ‖x - z‖ := by rw [norm_sub_rev]
        linarith
      have hxw_hi : ‖x - w‖ ≤ 3 / 2 * ‖w - z‖ := by
        have htri : ‖x - w‖ ≤ ‖w - z‖ + ‖x - z‖ := by
          calc ‖x - w‖ = ‖(x - z) - (w - z)‖ := by ring_nf
            _ ≤ ‖x - z‖ + ‖w - z‖ := norm_sub_le _ _
            _ = ‖w - z‖ + ‖x - z‖ := add_comm _ _
        linarith
      have hzw_ne : z - w ≠ 0 := by
        rw [sub_ne_zero]; intro heq
        rw [heq, sub_self, norm_zero] at hzw_pos; exact lt_irrefl _ hzw_pos
      have hxw_ne : x - w ≠ 0 := norm_ne_zero_iff.1 (by linarith)
      have halg : 1 / (z - w) ^ 2 - 1 / (x - w) ^ 2 =
          (x - z) * ((x - w) + (z - w)) / ((z - w) ^ 2 * (x - w) ^ 2) := by
        field_simp; ring
      rw [halg, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_sub_rev z w]
      have hnum : ‖x - z‖ * ‖(x - w) + (z - w)‖ ≤ (ε / 2) * (5 / 2 * ‖w - z‖) := by
        refine mul_le_mul hx.le ?_ (norm_nonneg _) (half_pos hε).le
        exact (norm_add_le _ _).trans (by rw [norm_sub_rev z w]; linarith)
      have hden : ‖w - z‖ ^ 2 * (‖w - z‖ / 2) ^ 2 ≤ ‖w - z‖ ^ 2 * ‖x - w‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hxw_lo 2) (sq_nonneg _)
      have hden_pos : 0 < ‖w - z‖ ^ 2 * (‖w - z‖ / 2) ^ 2 := by positivity
      calc ‖x - z‖ * ‖(x - w) + (z - w)‖ / (‖w - z‖ ^ 2 * ‖x - w‖ ^ 2)
          ≤ ((ε / 2) * (5 / 2 * ‖w - z‖)) / (‖w - z‖ ^ 2 * (‖w - z‖ / 2) ^ 2) :=
            div_le_div₀ (by positivity) hnum hden_pos hden
        _ = 5 * ε * ‖w - z‖ ^ (-3 : ℝ) := by
            rw [Real.rpow_neg hzw_pos.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
            have hne : ‖w - z‖ ≠ 0 := hzw_pos.ne'
            field_simp
    have hstep1 : ‖beurlingTrunc ε φ z - beurlingTrunc (ε / 2) φ₂ x‖ₑ ≤
        ENNReal.ofReal (5 * ε / Real.pi) *
          ∫⁻ w in {w : ℂ | ε < ‖w - z‖}, ENNReal.ofReal (‖w - z‖ ^ (-3 : ℝ)) * ‖φ w‖ₑ := by
      rw [hdiff_eq, eNorm_eq_ofReal_norm, norm_mul, norm_neg, one_div, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, ENNReal.ofReal_mul (inv_nonneg.2 Real.pi_pos.le),
        ← eNorm_eq_ofReal_norm]
      calc ENNReal.ofReal Real.pi⁻¹ *
            ‖∫ w in {w : ℂ | ε < ‖w - z‖}, φ w * (1 / (z - w) ^ 2 - 1 / (x - w) ^ 2)‖ₑ
          ≤ ENNReal.ofReal Real.pi⁻¹ *
              ∫⁻ w in {w : ℂ | ε < ‖w - z‖}, ‖φ w * (1 / (z - w) ^ 2 - 1 / (x - w) ^ 2)‖ₑ :=
            mul_le_mul_of_nonneg_left (eNorm_integral_le_lintegral_eNorm _) zero_le
        _ ≤ ENNReal.ofReal Real.pi⁻¹ *
              ∫⁻ w in {w : ℂ | ε < ‖w - z‖},
                ENNReal.ofReal (5 * ε) * (ENNReal.ofReal (‖w - z‖ ^ (-3 : ℝ)) * ‖φ w‖ₑ) := by
            refine mul_le_mul_of_nonneg_left
              (setLIntegral_mono' (measurableSet_gt_norm_sub z ε) fun w hw => ?_) zero_le
            rw [eNorm_eq_ofReal_norm, norm_mul, mul_comm ‖φ w‖,
              ENNReal.ofReal_mul (norm_nonneg _), ← eNorm_eq_ofReal_norm (φ w), ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity)]
            exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hker w hw)) zero_le
        _ = ENNReal.ofReal (5 * ε / Real.pi) *
              ∫⁻ w in {w : ℂ | ε < ‖w - z‖}, ENNReal.ofReal (‖w - z‖ ^ (-3 : ℝ)) * ‖φ w‖ₑ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
              ← ENNReal.ofReal_mul (inv_nonneg.2 Real.pi_pos.le)]
            congr 2; ring
    set A : ℕ → Set ℂ := fun k =>
      {w : ℂ | (2 : ℝ) ^ k * ε < ‖w - z‖ ∧ ‖w - z‖ ≤ (2 : ℝ) ^ (k + 1) * ε}
    have hA_meas : ∀ k, MeasurableSet (A k) := fun k =>
      (measurableSet_gt_norm_sub z ((2 : ℝ) ^ k * ε)).inter
        (measurableSet_le (continuous_id.sub continuous_const).norm.measurable measurable_const)
    have hcov : {w : ℂ | ε < ‖w - z‖} ⊆ ⋃ k : ℕ, A k := by
      intro w hw
      have hgt1 : 1 < ‖w - z‖ / ε := (one_lt_div hε).2 hw
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (‖w - z‖ / ε) (by norm_num : (1 : ℝ) < 2)
      let P : ℕ → Prop := fun m => ‖w - z‖ / ε ≤ (2 : ℝ) ^ m
      have hP : ∃ m, P m := ⟨N, hN.le⟩
      set m := Nat.find hP
      have hm_le : ‖w - z‖ / ε ≤ (2 : ℝ) ^ m := Nat.find_spec hP
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm' : m = 0 := Nat.eq_zero_of_not_pos hm0
        rw [hm', pow_zero] at hm_le; linarith
      refine mem_iUnion.2 ⟨m - 1, ?_, ?_⟩
      · have hlt : ¬ P (m - 1) := Nat.find_min hP (by omega)
        simp only [P, not_le] at hlt
        rwa [lt_div_iff₀ hε] at hlt
      · have hm1 : m - 1 + 1 = m := by omega
        rw [hm1]
        rwa [div_le_iff₀ hε] at hm_le
    have hAk_bound : ∀ k : ℕ,
        ∫⁻ w in A k, ENNReal.ofReal (‖w - z‖ ^ (-3 : ℝ)) * ‖φ w‖ₑ ≤
          ENNReal.ofReal (16 * Real.pi / ε * (1 / 2 : ℝ) ^ k) * M₁ := by
      intro k
      have hrk : 0 < (2 : ℝ) ^ (k + 2) * ε := by positivity
      have hsub_ball : A k ⊆ Metric.ball z ((2 : ℝ) ^ (k + 2) * ε) := by
        intro w hw
        rw [Metric.mem_ball, dist_eq_norm]
        have h2pow : (2 : ℝ) ^ (k + 1) * ε < (2 : ℝ) ^ (k + 2) * ε := by
          rw [pow_succ _ (k + 1)]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (k + 1)]
        exact hw.2.trans_lt h2pow
      have havg_le : ∫⁻ w in Metric.ball z ((2 : ℝ) ^ (k + 2) * ε), ‖φ w‖ₑ ≤
          volume (Metric.ball z ((2 : ℝ) ^ (k + 2) * ε)) * M₁ := by
        have hle : ⨍⁻ w in Metric.ball z ((2 : ℝ) ^ (k + 2) * ε), ‖φ w‖ₑ ∂volume ≤ M₁ :=
          le_iSup (fun r : {r : ℝ // 0 < r} => ⨍⁻ w in Metric.ball z r.1, ‖φ w‖ₑ ∂volume)
            ⟨(2 : ℝ) ^ (k + 2) * ε, hrk⟩
        rwa [setLAverage_eq, ENNReal.div_le_iff_le_mul (Or.inl (volume_ball_complex_pos hrk).ne')
          (Or.inl (volume_ball_complex_ne_top z _)), mul_comm M₁] at hle
      calc ∫⁻ w in A k, ENNReal.ofReal (‖w - z‖ ^ (-3 : ℝ)) * ‖φ w‖ₑ
          ≤ ∫⁻ w in A k, ENNReal.ofReal (((2 : ℝ) ^ k * ε) ^ (-3 : ℝ)) * ‖φ w‖ₑ := by
            refine setLIntegral_mono' (hA_meas k) fun w hw => ?_
            refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
            exact Real.rpow_le_rpow_of_nonpos (by positivity) hw.1.le (by norm_num)
        _ = ENNReal.ofReal (((2 : ℝ) ^ k * ε) ^ (-3 : ℝ)) * ∫⁻ w in A k, ‖φ w‖ₑ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k * ε) ^ (-3 : ℝ)) *
              (volume (Metric.ball z ((2 : ℝ) ^ (k + 2) * ε)) * M₁) :=
            mul_le_mul_of_nonneg_left ((lintegral_mono_set hsub_ball).trans havg_le) zero_le
        _ = ENNReal.ofReal (16 * Real.pi / ε * (1 / 2 : ℝ) ^ k) * M₁ := by
            rw [← mul_assoc, Complex.volume_ball, ← ENNReal.ofReal_pow hrk.le 2,
              ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            have hcoe : (NNReal.pi : ℝ) = Real.pi := rfl
            rw [hcoe, Real.rpow_neg (by positivity), show (3 : ℝ) = (3 : ℕ) by norm_num,
              Real.rpow_natCast]
            have hpow : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by rw [pow_add]; ring
            rw [hpow]
            have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
            have hε0 : ε ≠ 0 := hε.ne'
            rw [one_div, inv_pow]
            field_simp; ring
    have hsum_ann : ∫⁻ w in {w : ℂ | ε < ‖w - z‖},
          ENNReal.ofReal (‖w - z‖ ^ (-3 : ℝ)) * ‖φ w‖ₑ ≤
        ENNReal.ofReal (32 * Real.pi / ε) * M₁ := by
      calc ∫⁻ w in {w : ℂ | ε < ‖w - z‖}, ENNReal.ofReal (‖w - z‖ ^ (-3 : ℝ)) * ‖φ w‖ₑ
          ≤ ∫⁻ w in ⋃ k : ℕ, A k, ENNReal.ofReal (‖w - z‖ ^ (-3 : ℝ)) * ‖φ w‖ₑ :=
            lintegral_mono_set hcov
        _ ≤ ∑' k : ℕ, ∫⁻ w in A k, ENNReal.ofReal (‖w - z‖ ^ (-3 : ℝ)) * ‖φ w‖ₑ :=
            lintegral_iUnion_le _ _
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (16 * Real.pi / ε * (1 / 2 : ℝ) ^ k) * M₁ :=
            tsum_le_tsum hAk_bound
        _ = (∑' k : ℕ, ENNReal.ofReal (16 * Real.pi / ε * (1 / 2 : ℝ) ^ k)) * M₁ :=
            ENNReal.tsum_mul_right
        _ = ENNReal.ofReal (32 * Real.pi / ε) * M₁ := by
            congr 1
            have hsumm : Summable fun k : ℕ => 16 * Real.pi / ε * (1 / 2 : ℝ) ^ k :=
              (summable_geometric_two).mul_left _
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm,
              tsum_mul_left, tsum_geometric_two]
            congr 1; ring
    calc ‖beurlingTrunc ε φ z - beurlingTrunc (ε / 2) φ₂ x‖ₑ
        ≤ ENNReal.ofReal (5 * ε / Real.pi) * (ENNReal.ofReal (32 * Real.pi / ε) * M₁) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hsum_ann zero_le)
      _ = 160 * M₁ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          have h160 : (5 * ε / Real.pi) * (32 * Real.pi / ε) = 160 := by
            have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
            have hε0 : ε ≠ 0 := hε.ne'
            field_simp; ring
          rw [h160, ENNReal.ofReal_ofNat]
  have hφ₁_L1 : ∫⁻ w, ‖φ₁ w‖ₑ ≤ 16 * volume D * M₁ := by
    have hsub : Bε ⊆ Metric.ball z (2 * ε) :=
      Metric.closedBall_subset_ball (by linarith)
    have havg : ∫⁻ w in Metric.ball z (2 * ε), ‖φ w‖ₑ ≤ volume (Metric.ball z (2 * ε)) * M₁ := by
      have hle : ⨍⁻ w in Metric.ball z (2 * ε), ‖φ w‖ₑ ∂volume ≤ M₁ :=
        le_iSup (fun r : {r : ℝ // 0 < r} => ⨍⁻ w in Metric.ball z r.1, ‖φ w‖ₑ ∂volume)
          ⟨2 * ε, by linarith⟩
      rwa [setLAverage_eq, ENNReal.div_le_iff_le_mul
        (Or.inl (volume_ball_complex_pos (by linarith)).ne')
        (Or.inl (volume_ball_complex_ne_top z _)), mul_comm M₁] at hle
    have hvol16 : volume (Metric.ball z (2 * ε)) = 16 * volume D := by
      rw [hDdef, show 2 * ε = 4 * (ε / 2) by ring, volume_ball_complex_mul z (by norm_num)]
      have h16 : ENNReal.ofReal ((4 : ℝ) ^ 2) = 16 := by norm_num
      rw [h16]
    calc ∫⁻ w, ‖φ₁ w‖ₑ = ∫⁻ w in Bε, ‖φ w‖ₑ := by
          rw [← lintegral_indicator hBε_meas]
          refine lintegral_congr fun w => ?_
          by_cases hw : w ∈ Bε <;> simp [φ₁, hw]
      _ ≤ ∫⁻ w in Metric.ball z (2 * ε), ‖φ w‖ₑ := lintegral_mono_set hsub
      _ ≤ volume (Metric.ball z (2 * ε)) * M₁ := havg
      _ = 16 * volume D * M₁ := by rw [hvol16]
  set E₁ : Set ℂ := D ∩ {x : ℂ | 4 * M₂ < ‖(beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) x‖ₑ}
  set E₂ : Set ℂ := D ∩ {x : ℂ | 4608 * M₁ < ‖(beurlingL2 (hφ₁_2.toLp φ₁) : ℂ → ℂ) x‖ₑ}
  have hE₁ : volume E₁ ≤ (4 : ℝ≥0∞)⁻¹ * volume D := by
    have havg2 : ∫⁻ x in D, ‖(beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) x‖ₑ ≤ volume D * M₂ := by
      have hle : ⨍⁻ x in D, ‖(beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) x‖ₑ ∂volume ≤ M₂ :=
        le_iSup (fun r : {r : ℝ // 0 < r} =>
          ⨍⁻ x in Metric.ball z r.1, ‖(beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) x‖ₑ ∂volume)
          ⟨ε / 2, half_pos hε⟩
      rwa [setLAverage_eq, ENNReal.div_le_iff_le_mul (Or.inl hD_pos.ne') (Or.inl hD_ne_top),
        mul_comm] at hle
    rcases eq_or_ne M₂ 0 with hM₂0 | hM₂0
    · rw [hM₂0, mul_zero] at havg2
      have hzero_ae : ∀ᵐ x ∂(volume.restrict D),
          ‖(beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) x‖ₑ = 0 :=
        (lintegral_eq_zero_iff' (Lp.aestronglyMeasurable _).eNorm.restrict).1
          (le_antisymm havg2 zero_le)
      have hvol0 : volume E₁ = 0 := by
        have h1 : (volume.restrict D) {x : ℂ | 0 < ‖(beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) x‖ₑ} =
            0 := by
          rw [ae_iff] at hzero_ae
          exact measure_mono_null (fun x hx => ne_of_gt hx) hzero_ae
        rw [Measure.restrict_apply' hD_meas, inter_comm] at h1
        simpa [E₁, hM₂0] using h1
      rw [hvol0]; exact zero_le
    · have hge := mul_meas_ge_le_lintegral₀ (μ := volume.restrict D)
        (Lp.aestronglyMeasurable (beurlingL2 (φ.toLp 2 volume))).eNorm.restrict (4 * M₂)
      have hle1 : (4 * M₂) * volume E₁ ≤ volume D * M₂ := by
        have hm : volume E₁ ≤
            (volume.restrict D) {x : ℂ | 4 * M₂ ≤ ‖(beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) x‖ₑ} := by
          rw [Measure.restrict_apply' hD_meas]
          exact measure_mono fun x hx =>
            ⟨show 4 * M₂ ≤ ‖(beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) x‖ₑ from le_of_lt hx.2, hx.1⟩
        exact ((mul_le_mul_of_nonneg_left hm zero_le).trans hge).trans havg2
      have h4M_0 : 4 * M₂ ≠ 0 := mul_ne_zero (by norm_num) hM₂0
      have h4M_t : 4 * M₂ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hM₂fin
      calc volume E₁ = (4 * M₂)⁻¹ * ((4 * M₂) * volume E₁) :=
            (ENNReal.inv_mul_cancel_left h4M_0 h4M_t).symm
        _ ≤ (4 * M₂)⁻¹ * (volume D * M₂) := mul_le_mul_of_nonneg_left hle1 zero_le
        _ = (4 : ℝ≥0∞)⁻¹ * volume D * (M₂⁻¹ * M₂) := by
            rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]; ring
        _ = (4 : ℝ≥0∞)⁻¹ * volume D := by rw [ENNReal.inv_mul_cancel hM₂0 hM₂fin, mul_one]
  have hE₂ : volume E₂ ≤ (4 : ℝ≥0∞)⁻¹ * volume D := by
    rcases eq_or_ne M₁ 0 with hM₁0 | hM₁0
    · rw [hM₁0, mul_zero] at hφ₁_L1
      have hφ₁_ae0 : φ₁ =ᵐ[volume] 0 := by
        have h0 := (lintegral_eq_zero_iff' hφ₁_1.aestronglyMeasurable.eNorm).1
          (le_antisymm hφ₁_L1 zero_le)
        filter_upwards [h0] with w hw
        simpa [eNorm_eq_zero] using hw
      have htoLp0 : hφ₁_2.toLp φ₁ = 0 := by
        apply Lp.ext
        filter_upwards [hφ₁_2.coeFn_toLp, hφ₁_ae0, Lp.coeFn_zero ℂ 2 volume] with w h1 h2 h3
        rw [h1, h2, h3]
      have hB0 : (beurlingL2 (hφ₁_2.toLp φ₁) : ℂ → ℂ) =ᵐ[volume] 0 := by
        rw [htoLp0, map_zero]; exact Lp.coeFn_zero ℂ 2 volume
      have hvol0 : volume E₂ = 0 := by
        have hsub : E₂ ⊆ {x : ℂ | (beurlingL2 (hφ₁_2.toLp φ₁) : ℂ → ℂ) x ≠ 0} := by
          intro x hx
          have hgt : 0 < ‖(beurlingL2 (hφ₁_2.toLp φ₁) : ℂ → ℂ) x‖ₑ := by
            simpa [E₂, hM₁0] using hx.2
          intro heq; rw [heq, eNorm_zero] at hgt; exact lt_irrefl _ hgt
        exact measure_mono_null hsub (ae_iff.1 hB0)
      rw [hvol0]; exact zero_le
    · have hweak := beurlingL2_weak_one_one hφ₁_1 hφ₁_2 (4608 * M₁)
      have hle1 : (4608 * M₁) * volume E₂ ≤ 1152 * volume D * M₁ := by
        calc (4608 * M₁) * volume E₂
            ≤ (4608 * M₁) *
                volume {x : ℂ | 4608 * M₁ < ‖(beurlingL2 (hφ₁_2.toLp φ₁) : ℂ → ℂ) x‖ₑ} :=
              mul_le_mul_of_nonneg_left (measure_mono inter_subset_right) zero_le
          _ ≤ 72 * ∫⁻ w, ‖φ₁ w‖ₑ := hweak
          _ ≤ 72 * (16 * volume D * M₁) := mul_le_mul_of_nonneg_left hφ₁_L1 zero_le
          _ = 1152 * volume D * M₁ := by ring
      have h4608_0 : 4608 * M₁ ≠ 0 := mul_ne_zero (by norm_num) hM₁0
      have h4608_t : 4608 * M₁ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hM₁fin
      have hdiv4 : (4608 : ℝ≥0∞)⁻¹ * 1152 = (4 : ℝ≥0∞)⁻¹ := by
        rw [show (4608 : ℝ≥0∞) = 4 * 1152 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
          ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one]
      calc volume E₂ = (4608 * M₁)⁻¹ * ((4608 * M₁) * volume E₂) :=
            (ENNReal.inv_mul_cancel_left h4608_0 h4608_t).symm
        _ ≤ (4608 * M₁)⁻¹ * (1152 * volume D * M₁) := mul_le_mul_of_nonneg_left hle1 zero_le
        _ = ((4608 : ℝ≥0∞)⁻¹ * 1152) * volume D * (M₁⁻¹ * M₁) := by
            rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]; ring
        _ = (4 : ℝ≥0∞)⁻¹ * volume D := by
            rw [hdiv4, ENNReal.inv_mul_cancel hM₁0 hM₁fin, mul_one]
  have hD_rem_pos : volume (D \ (E₁ ∪ E₂)) ≠ 0 := by
    intro h0
    have hle : volume D ≤ volume (E₁ ∪ E₂) + volume (D \ (E₁ ∪ E₂)) := by
      have hsub : D ⊆ (E₁ ∪ E₂) ∪ (D \ (E₁ ∪ E₂)) := fun x hx => by
        by_cases h : x ∈ E₁ ∪ E₂
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩
      exact (measure_mono hsub).trans (measure_union_le _ _)
    rw [h0, add_zero] at hle
    have hhalf : volume (E₁ ∪ E₂) ≤ (2 : ℝ≥0∞)⁻¹ * volume D := by
      calc volume (E₁ ∪ E₂) ≤ volume E₁ + volume E₂ := measure_union_le _ _
        _ ≤ (4 : ℝ≥0∞)⁻¹ * volume D + (4 : ℝ≥0∞)⁻¹ * volume D := add_le_add hE₁ hE₂
        _ = ((4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹) * volume D := (add_mul _ _ _).symm
        _ = (2 : ℝ≥0∞)⁻¹ * volume D := by
            congr 1
            rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
              ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
              ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]
    have hcontra : volume D ≤ (2 : ℝ≥0∞)⁻¹ * volume D := hle.trans hhalf
    have hlt : (2 : ℝ≥0∞)⁻¹ * volume D < 1 * volume D := by
      rw [mul_comm, mul_comm (1 : ℝ≥0∞)]
      exact ENNReal.mul_lt_mul_right hD_pos.ne' hD_ne_top (by norm_num)
    rw [one_mul] at hlt
    exact (hlt.trans_le hcontra).false
  have hadd_Lp : φ.toLp 2 volume = hφ₁_2.toLp φ₁ + hφ₂_2.toLp φ₂ := by
    apply Lp.ext
    filter_upwards [SchwartzMap.coeFn_toLp φ 2 volume,
      Lp.coeFn_add (hφ₁_2.toLp φ₁) (hφ₂_2.toLp φ₂),
      hφ₁_2.coeFn_toLp, hφ₂_2.coeFn_toLp] with w h1 hadd h2 h3
    simp only [Pi.add_apply] at hadd
    rw [h1, hadd, h2, h3]
    by_cases hw : w ∈ Bε <;> simp [φ₁, φ₂, hw]
  have hB_add : ∀ᵐ x ∂(volume.restrict D),
      (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) x =
        (beurlingL2 (hφ₁_2.toLp φ₁) : ℂ → ℂ) x + (beurlingL2 (hφ₂_2.toLp φ₂) : ℂ → ℂ) x := by
    refine ae_restrict_of_ae ?_
    rw [hadd_Lp, map_add]
    exact Lp.coeFn_add (beurlingL2 (hφ₁_2.toLp φ₁)) (beurlingL2 (hφ₂_2.toLp φ₂))
  have hex : ∃ x ∈ D \ (E₁ ∪ E₂),
      (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) x =
        (beurlingL2 (hφ₁_2.toLp φ₁) : ℂ → ℂ) x + (beurlingL2 (hφ₂_2.toLp φ₂) : ℂ → ℂ) x ∧
      (beurlingL2 (hφ₂_2.toLp φ₂) : ℂ → ℂ) x = beurlingTrunc (ε / 2) φ₂ x := by
    by_contra hall
    push Not at hall
    have hnull : (volume.restrict D) (D \ (E₁ ∪ E₂)) = 0 := by
      have hae : ∀ᵐ x ∂(volume.restrict D),
          (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) x =
            (beurlingL2 (hφ₁_2.toLp φ₁) : ℂ → ℂ) x + (beurlingL2 (hφ₂_2.toLp φ₂) : ℂ → ℂ) x ∧
          (beurlingL2 (hφ₂_2.toLp φ₂) : ℂ → ℂ) x = beurlingTrunc (ε / 2) φ₂ x :=
        hB_add.and hφ₂_ae
      rw [ae_iff] at hae
      have hsub : D \ (E₁ ∪ E₂) ⊆ {x : ℂ | ¬(
          (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) x =
            (beurlingL2 (hφ₁_2.toLp φ₁) : ℂ → ℂ) x + (beurlingL2 (hφ₂_2.toLp φ₂) : ℂ → ℂ) x ∧
          (beurlingL2 (hφ₂_2.toLp φ₂) : ℂ → ℂ) x = beurlingTrunc (ε / 2) φ₂ x)} :=
        fun x hx ⟨h1, h2⟩ => hall x hx h1 h2
      exact measure_mono_null hsub hae
    rw [Measure.restrict_apply' hD_meas, inter_eq_left.2 sdiff_subset] at hnull
    exact hD_rem_pos hnull
  obtain ⟨x, ⟨hxD, hxnot⟩, hxadd, hxtrunc⟩ := hex
  have hx1 : ‖(beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) x‖ₑ ≤ 4 * M₂ :=
    not_lt.1 fun hlt => hxnot (Or.inl ⟨hxD, hlt⟩)
  have hx2 : ‖(beurlingL2 (hφ₁_2.toLp φ₁) : ℂ → ℂ) x‖ₑ ≤ 4608 * M₁ :=
    not_lt.1 fun hlt => hxnot (Or.inr ⟨hxD, hlt⟩)
  have hx3 : ‖beurlingTrunc (ε / 2) φ₂ x‖ₑ ≤ 4 * M₂ + 4608 * M₁ := by
    have heq : beurlingTrunc (ε / 2) φ₂ x =
        (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) x - (beurlingL2 (hφ₁_2.toLp φ₁) : ℂ → ℂ) x := by
      rw [← hxtrunc, hxadd]; ring
    rw [heq]
    exact eNorm_sub_le.trans (add_le_add hx1 hx2)
  calc ‖beurlingTrunc ε φ z‖ₑ
      = ‖(beurlingTrunc ε φ z - beurlingTrunc (ε / 2) φ₂ x) + beurlingTrunc (ε / 2) φ₂ x‖ₑ := by
        ring_nf
    _ ≤ ‖beurlingTrunc ε φ z - beurlingTrunc (ε / 2) φ₂ x‖ₑ + ‖beurlingTrunc (ε / 2) φ₂ x‖ₑ :=
        eNorm_add_le _ _
    _ ≤ 160 * M₁ + (4 * M₂ + 4608 * M₁) := add_le_add (hdiff_le x hxD) hx3
    _ = 4768 * M₁ + 4 * M₂ := by ring

private noncomputable def beurlingMax (f : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  ⨆ q : {q : ℚ // 0 < q}, ‖beurlingTrunc (q.1 : ℝ) f z‖ₑ

private lemma eNorm_beurlingTrunc_le_beurlingMax {p : ℝ} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖beurlingTrunc ε f z‖ₑ ≤ beurlingMax f z := by
  have hcont := continuousOn_beurlingTrunc_of_memLp hp hf z
  choose q hq_gt hq_lt using fun n : ℕ =>
    exists_rat_btwn (show ε < ε + 1 / ((n : ℝ) + 1) by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  have hq_pos : ∀ n, (0 : ℚ) < q n := fun n => by
    exact_mod_cast hε.trans (hq_gt n)
  have hq_tend : Tendsto (fun n : ℕ => (q n : ℝ)) atTop (𝓝[Ioi 0] ε) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n => hε.trans (hq_gt n))
    have hdiff : Tendsto (fun n : ℕ => (q n : ℝ) - ε) atTop (𝓝 0) :=
      squeeze_zero_norm'
        (Eventually.of_forall fun n => by
          rw [Real.norm_of_nonneg (sub_nonneg.2 (hq_gt n).le)]
          linarith [hq_lt n])
        tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (hdiff.add_const ε)
  have ht_val : Tendsto (fun n : ℕ => beurlingTrunc (q n : ℝ) f z) atTop
      (𝓝 (beurlingTrunc ε f z)) :=
    (hcont ε hε).tendsto.comp hq_tend
  have ht_eNorm : Tendsto (fun n : ℕ => ‖beurlingTrunc (q n : ℝ) f z‖ₑ) atTop
      (𝓝 ‖beurlingTrunc ε f z‖ₑ) :=
    (continuous_eNorm.tendsto _).comp ht_val
  exact le_of_tendsto' ht_eNorm fun n =>
    le_iSup (fun r : {q : ℚ // 0 < q} => ‖beurlingTrunc (r.1 : ℝ) f z‖ₑ) ⟨q n, hq_pos n⟩

private lemma eNorm_beurlingTrunc_le_of_memLp {p : ℝ} (hp : 1 < p) {g : ℂ → ℂ}
    (hg : MemLp g (ENNReal.ofReal p) volume) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖beurlingTrunc ε g z‖ₑ ≤
      ENNReal.ofReal (Real.pi⁻¹ *
        (-2 * Real.pi * ε ^ (-2 * (p / (p - 1)) + 2) / (-2 * (p / (p - 1)) + 2)) ^
          (1 / (p / (p - 1)))) *
        eLpNorm g (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  set q : ℝ := p / (p - 1) with hqdef
  have hq1 : 1 < q := by rw [hqdef, one_lt_div (by linarith)]; linarith
  have hq0 : 0 < q := by linarith
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hker_int : ∫⁻ w in {w : ℂ | ε < ‖w - z‖}, ENNReal.ofReal (‖w - z‖ ^ (-2 : ℝ)) ^ q =
      ENNReal.ofReal (-2 * Real.pi * ε ^ (-2 * q + 2) / (-2 * q + 2)) := by
    have hcongr : ∀ w ∈ {w : ℂ | ε < ‖w - z‖},
        ENNReal.ofReal (‖w - z‖ ^ (-2 : ℝ)) ^ q = ENNReal.ofReal (‖w - z‖ ^ (-2 * q)) := by
      intro w _
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq0.le,
        ← Real.rpow_mul (norm_nonneg _)]
    rw [setLIntegral_congr_fun (measurableSet_gt_norm_sub z ε) hcongr,
      ← lintegral_indicator (measurableSet_gt_norm_sub z ε)]
    have hrew : (fun w : ℂ => {w : ℂ | ε < ‖w - z‖}.indicator
        (fun w => ENNReal.ofReal (‖w - z‖ ^ (-2 * q))) w) =
        fun w => {u : ℂ | ε < ‖u‖}.indicator
          (fun u => ENNReal.ofReal (‖u‖ ^ (-2 * q))) (w - z) := by
      ext w; simp [Set.indicator_apply]
    rw [hrew, lintegral_sub_right_eq_self _ z, lintegral_indicator (measurableSet_gt_norm ε)]
    exact lintegral_norm_rpow_Ioi (by linarith) hε
  have hpos_val : 0 ≤ -2 * Real.pi * ε ^ (-2 * q + 2) / (-2 * q + 2) := by
    refine div_nonneg_of_nonpos ?_ (by linarith)
    have : 0 ≤ 2 * Real.pi * ε ^ (-2 * q + 2) := by positivity
    linarith
  rw [beurlingTrunc, eNorm_eq_ofReal_norm, norm_mul, norm_neg, one_div, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, ENNReal.ofReal_mul (inv_nonneg.2 Real.pi_pos.le),
    ← eNorm_eq_ofReal_norm]
  calc ENNReal.ofReal Real.pi⁻¹ * ‖∫ w in {w : ℂ | ε < ‖w - z‖}, g w / (z - w) ^ 2‖ₑ
      ≤ ENNReal.ofReal Real.pi⁻¹ * ∫⁻ w in {w : ℂ | ε < ‖w - z‖}, ‖g w / (z - w) ^ 2‖ₑ :=
        mul_le_mul_of_nonneg_left (eNorm_integral_le_lintegral_eNorm _) zero_le
    _ = ENNReal.ofReal Real.pi⁻¹ *
          ∫⁻ w in {w : ℂ | ε < ‖w - z‖}, ‖g w‖ₑ * ENNReal.ofReal (‖w - z‖ ^ (-2 : ℝ)) := by
        congr 1
        refine setLIntegral_congr_fun (measurableSet_gt_norm_sub z ε) fun w hw => ?_
        have hpos : 0 < ‖w - z‖ := hε.trans hw
        rw [eNorm_eq_ofReal_norm, eNorm_eq_ofReal_norm, norm_div, norm_pow, norm_sub_rev z w,
          div_eq_mul_inv, ENNReal.ofReal_mul (norm_nonneg _), Real.rpow_neg hpos.le,
          Real.rpow_two]
    _ ≤ ENNReal.ofReal Real.pi⁻¹ *
          ((∫⁻ w in {w : ℂ | ε < ‖w - z‖}, ‖g w‖ₑ ^ p) ^ (1 / p) *
            (∫⁻ w in {w : ℂ | ε < ‖w - z‖}, ENNReal.ofReal (‖w - z‖ ^ (-2 : ℝ)) ^ q) ^ (1 / q)) :=
        mul_le_mul_of_nonneg_left
          (ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq hg.aestronglyMeasurable.eNorm.restrict
            (ENNReal.measurable_ofReal.comp
              ((continuous_id.sub continuous_const).norm.measurable.pow_const _)).aemeasurable)
          zero_le
    _ ≤ ENNReal.ofReal Real.pi⁻¹ *
          ((∫⁻ w, ‖g w‖ₑ ^ p) ^ (1 / p) *
            ENNReal.ofReal (-2 * Real.pi * ε ^ (-2 * q + 2) / (-2 * q + 2)) ^ (1 / q)) := by
        rw [hker_int]
        gcongr
        exact Measure.restrict_le_self
    _ = ENNReal.ofReal (Real.pi⁻¹ *
          (-2 * Real.pi * ε ^ (-2 * q + 2) / (-2 * q + 2)) ^ (1 / q)) *
          eLpNorm g (ENNReal.ofReal p) volume := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
          ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
          ENNReal.ofReal_rpow_of_nonneg hpos_val (by positivity),
          ENNReal.ofReal_mul (inv_nonneg.2 Real.pi_pos.le)]
        ring

private lemma tendsto_beurlingTrunc_of_tendsto_Lp {p : ℝ} (hp : 1 < p)
    {f : ℂ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) {φ : ℕ → 𝓢(ℂ, ℂ)}
    (hlim : Tendsto (fun n => eLpNorm (f - ⇑(φ n)) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    Tendsto (fun n => beurlingTrunc ε (φ n) z) atTop (𝓝 (beurlingTrunc ε f z)) := by
  have hsub_eq : ∀ n, beurlingTrunc ε f z - beurlingTrunc ε (φ n) z =
      beurlingTrunc ε (f - ⇑(φ n)) z := fun n => by
    have h1 := integrableOn_beurlingTrunc_of_memLp hp.le hf hε z
    have h2 := integrableOn_beurlingTrunc_of_memLp hp.le
      ((φ n).memLp (ENNReal.ofReal p) volume) hε z
    simp only [beurlingTrunc]
    rw [← mul_sub, ← integral_sub h1 h2]
    congr 1; refine setIntegral_congr_fun (measurableSet_gt_norm_sub z ε) fun w _ => by
      simp only [Pi.sub_apply]; ring
  set C : ℝ := Real.pi⁻¹ *
    (-2 * Real.pi * ε ^ (-2 * (p / (p - 1)) + 2) / (-2 * (p / (p - 1)) + 2)) ^
      (1 / (p / (p - 1)))
  have hbound : ∀ n, ‖beurlingTrunc ε (φ n) z - beurlingTrunc ε f z‖ₑ ≤
      ENNReal.ofReal C * eLpNorm (f - ⇑(φ n)) (ENNReal.ofReal p) volume := fun n => by
    rw [← eNorm_neg, neg_sub, hsub_eq n]
    exact eNorm_beurlingTrunc_le_of_memLp hp (hf.sub ((φ n).memLp (ENNReal.ofReal p) volume)) hε z
  have ht0 : Tendsto (fun n => ENNReal.ofReal C *
      eLpNorm (f - ⇑(φ n)) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun n => ‖beurlingTrunc ε (φ n) z - beurlingTrunc ε f z‖ₑ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0 (fun _ => zero_le) hbound
  have htoReal := (ENNReal.tendsto_toReal (by norm_num : (0 : ℝ≥0∞) ≠ ∞)).comp h0
  rw [ENNReal.toReal_zero] at htoReal
  refine htoReal.congr fun n => ?_
  rw [Function.comp_apply, eNorm_eq_ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]

private lemma aestronglyMeasurable_beurlingTrunc_of_memLp {p : ℝ} (hp : 1 < p)
    {f : ℂ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) {ε : ℝ} (hε : 0 < ε) :
    AEStronglyMeasurable (beurlingTrunc ε f) volume := by
  let := fact_one_le_ofReal hp
  obtain ⟨φ, hφ_lim⟩ := exists_schwartz_tendsto_Lp (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
    (hf.toLp f)
  have heLp : Tendsto (fun n => eLpNorm (f - ⇑(φ n)) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    have ⟨δ, hδ, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ η := by
      rcases eq_or_ne η ∞ with rfl | hfin
      · exact ⟨1, one_pos, le_top⟩
      · refine ⟨η.toReal / 2, half_pos (ENNReal.toReal_pos hη.ne' hfin), ?_⟩
        rw [ENNReal.ofReal_le_iff_le_toReal hfin]
        linarith [ENNReal.toReal_pos hη.ne' hfin]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h1 δ hδ
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have hdist : ‖(φ n).toLp (ENNReal.ofReal p) volume - hf.toLp f‖ < δ := by
      simpa [Real.dist_eq] using hN n hn
    have hcongr : eLpNorm (f - ⇑(φ n)) (ENNReal.ofReal p) volume =
        ENNReal.ofReal ‖(φ n).toLp (ENNReal.ofReal p) volume - hf.toLp f‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        ← eLpNorm_neg (f - ⇑(φ n)), neg_sub]
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((φ n).toLp (ENNReal.ofReal p) volume) (hf.toLp f),
        SchwartzMap.coeFn_toLp (φ n) (ENNReal.ofReal p) volume, hf.coeFn_toLp] with z hsub h1 h2
      simp only [Pi.sub_apply] at hsub ⊢; rw [hsub, h1, h2]
    rw [hcongr]
    exact (ENNReal.ofReal_le_ofReal hdist.le).trans hδ_le
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n => beurlingTrunc ε (φ n))
    (fun n => (eLpNorm_beurlingTrunc_two_le ((φ n).memLp 2 volume) hε).1.aestronglyMeasurable)
    (Eventually.of_forall fun z => tendsto_beurlingTrunc_of_tendsto_Lp hp hf heLp hε z)

private lemma lintegral_rpow_add_le {a b : ℝ≥0∞} {p : ℝ} (hp : 0 < p) :
    (a + b) ^ p ≤ ENNReal.ofReal (2 ^ p) * (a ^ p + b ^ p) := by
  have h1 : a + b ≤ 2 * max a b := by
    rw [two_mul]; exact add_le_add (le_max_left a b) (le_max_right a b)
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := ENNReal.rpow_le_rpow h1 hp.le
    _ = 2 ^ p * (max a b) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp.le
    _ = ENNReal.ofReal (2 ^ p) * max (a ^ p) (b ^ p) := by
        rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp.le]
        congr 1
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab, max_eq_right (ENNReal.rpow_le_rpow hab hp.le)]
        · rw [max_eq_left hba, max_eq_left (ENNReal.rpow_le_rpow hba hp.le)]
    _ ≤ ENNReal.ofReal (2 ^ p) * (a ^ p + b ^ p) :=
        mul_le_mul_of_nonneg_left (max_le le_self_add le_add_self) zero_le

private noncomputable def beurlingMaxConst (p : ℝ) : ℝ :=
  2 ^ p * (4768 ^ p * (16 * (2 ^ p * p / (p - 1))) +
    4 ^ p * (16 * (2 ^ p * p / (p - 1))) * beurlingLpConst p ^ p)

private lemma beurlingMaxConst_nonneg {p : ℝ} (hp : 1 < p) : 0 ≤ beurlingMaxConst p := by
  have hCB := beurlingLpConst_nonneg hp
  unfold beurlingMaxConst; positivity

private lemma lintegral_rpow_beurlingMax_schwartz_le {p : ℝ} (hp : 1 < p) (φ : 𝓢(ℂ, ℂ)) :
    ∫⁻ z, beurlingMax φ z ^ p ≤ ENNReal.ofReal (beurlingMaxConst p) * ∫⁻ w, ‖φ w‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  set C_HL : ℝ := 16 * (2 ^ p * p / (p - 1))
  set C_B : ℝ := beurlingLpConst p
  have hpt : ∀ z, beurlingMax φ z ^ p ≤
      ENNReal.ofReal (2 ^ p) *
        (ENNReal.ofReal (4768 ^ p) * hlMaximal φ z ^ p +
          ENNReal.ofReal (4 ^ p) * hlMaximal (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z ^ p) := by
    intro z
    have hmax : beurlingMax φ z ≤
        4768 * hlMaximal φ z + 4 * hlMaximal (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z :=
      iSup_le fun q => cotlar_schwartz φ (by exact_mod_cast q.2) z
    calc beurlingMax φ z ^ p
        ≤ (4768 * hlMaximal φ z +
            4 * hlMaximal (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z) ^ p :=
          ENNReal.rpow_le_rpow hmax hp0.le
      _ ≤ ENNReal.ofReal (2 ^ p) *
            ((4768 * hlMaximal φ z) ^ p +
              (4 * hlMaximal (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z) ^ p) :=
          lintegral_rpow_add_le hp0
      _ = ENNReal.ofReal (2 ^ p) *
            (ENNReal.ofReal (4768 ^ p) * hlMaximal φ z ^ p +
              ENNReal.ofReal (4 ^ p) *
                hlMaximal (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z ^ p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ← ENNReal.ofReal_ofNat 4768, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le,
            ← ENNReal.ofReal_ofNat 4, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le]
  have hB_int : ∫⁻ z, ‖(beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z‖ₑ ^ p ≤
      ENNReal.ofReal (C_B ^ p) * ∫⁻ w, ‖φ w‖ₑ ^ p := by
    have htoLp : φ.toLp 2 volume = (φ.memLp 2 volume).toLp φ := by
      apply Lp.ext
      exact (SchwartzMap.coeFn_toLp φ 2 volume).trans (φ.memLp 2 volume).coeFn_toLp.symm
    have hb := eLpNorm_beurlingL2_le_all hp φ.integrable (φ.memLp 2 volume)
    rw [← htoLp,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
        ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable _),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
        ENNReal.ofReal_ne_top φ.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le] at hb
    have hpow := ENNReal.rpow_le_rpow hb hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (beurlingLpConst_nonneg hp) hp0.le] at hpow
    exact hpow
  calc ∫⁻ z, beurlingMax φ z ^ p
      ≤ ∫⁻ z, ENNReal.ofReal (2 ^ p) *
          (ENNReal.ofReal (4768 ^ p) * hlMaximal φ z ^ p +
            ENNReal.ofReal (4 ^ p) *
              hlMaximal (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z ^ p) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (2 ^ p) *
          (ENNReal.ofReal (4768 ^ p) * (∫⁻ z, hlMaximal φ z ^ p) +
            ENNReal.ofReal (4 ^ p) *
              ∫⁻ z, hlMaximal (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z ^ p) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left (((measurable_hlMaximal _).pow_const p).const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (2 ^ p) *
          (ENNReal.ofReal (4768 ^ p) * (ENNReal.ofReal C_HL * ∫⁻ w, ‖φ w‖ₑ ^ p) +
            ENNReal.ofReal (4 ^ p) *
              (ENNReal.ofReal C_HL * (ENNReal.ofReal (C_B ^ p) * ∫⁻ w, ‖φ w‖ₑ ^ p))) := by
        gcongr
        · exact lintegral_rpow_hlMaximal_le φ.continuous.aestronglyMeasurable.eNorm hp
        · exact (lintegral_rpow_hlMaximal_le (Lp.aestronglyMeasurable _).eNorm hp).trans
            (mul_le_mul_of_nonneg_left hB_int zero_le)
    _ = ENNReal.ofReal (beurlingMaxConst p) * ∫⁻ w, ‖φ w‖ₑ ^ p := by
        have hCB := beurlingLpConst_nonneg hp
        have hK_eq : ENNReal.ofReal (2 ^ p) *
            (ENNReal.ofReal (4768 ^ p) * ENNReal.ofReal C_HL +
              ENNReal.ofReal (4 ^ p) * (ENNReal.ofReal C_HL * ENNReal.ofReal (C_B ^ p))) =
            ENNReal.ofReal (beurlingMaxConst p) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
              (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; simp only [beurlingMaxConst, C_HL, C_B]; ring
        rw [← hK_eq]; ring

private theorem lintegral_rpow_beurlingMax_le {p : ℝ} (hp : 1 < p) {f : ℂ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    ∫⁻ z, beurlingMax f z ^ p ≤ ENNReal.ofReal (beurlingMaxConst p) * ∫⁻ w, ‖f w‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  let := fact_one_le_ofReal hp
  obtain ⟨φ, hφ_lim⟩ := exists_schwartz_tendsto_Lp (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
    (hf.toLp f)
  have heLp : Tendsto (fun n => eLpNorm (f - ⇑(φ n)) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    have ⟨δ, hδ, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ η := by
      rcases eq_or_ne η ∞ with rfl | hfin
      · exact ⟨1, one_pos, le_top⟩
      · refine ⟨η.toReal / 2, half_pos (ENNReal.toReal_pos hη.ne' hfin), ?_⟩
        rw [ENNReal.ofReal_le_iff_le_toReal hfin]
        linarith [ENNReal.toReal_pos hη.ne' hfin]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h1 δ hδ
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have hdist : ‖(φ n).toLp (ENNReal.ofReal p) volume - hf.toLp f‖ < δ := by
      simpa [Real.dist_eq] using hN n hn
    have hcongr : eLpNorm (f - ⇑(φ n)) (ENNReal.ofReal p) volume =
        ENNReal.ofReal ‖(φ n).toLp (ENNReal.ofReal p) volume - hf.toLp f‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        ← eLpNorm_neg (f - ⇑(φ n)), neg_sub]
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((φ n).toLp (ENNReal.ofReal p) volume) (hf.toLp f),
        SchwartzMap.coeFn_toLp (φ n) (ENNReal.ofReal p) volume, hf.coeFn_toLp] with z hsub h1 h2
      simp only [Pi.sub_apply] at hsub ⊢; rw [hsub, h1, h2]
    rw [hcongr]
    exact (ENNReal.ofReal_le_ofReal hdist.le).trans hδ_le
  have hnorm_lim : Tendsto (fun n => ∫⁻ w, ‖(φ n) w‖ₑ ^ p) atTop (𝓝 (∫⁻ w, ‖f w‖ₑ ^ p)) := by
    have h1 := hφ_lim.norm
    have hpow : Tendsto (fun n => ‖(φ n).toLp (ENNReal.ofReal p) volume‖ ^ p) atTop
        (𝓝 (‖hf.toLp f‖ ^ p)) :=
      (Real.continuousAt_rpow_const _ _ (Or.inr hp0.le)).tendsto.comp h1
    have hofR : Tendsto (fun n => ENNReal.ofReal (‖(φ n).toLp (ENNReal.ofReal p) volume‖ ^ p))
        atTop (𝓝 (ENNReal.ofReal (‖hf.toLp f‖ ^ p))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hpow
    have hLp_eq : ∀ {g : ℂ → ℂ} (hg : MemLp g (ENNReal.ofReal p) volume),
        ENNReal.ofReal (‖hg.toLp g‖ ^ p) = ∫⁻ w, ‖g w‖ₑ ^ p := fun {g} hg => by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), eLpNorm_congr_ae hg.coeFn_toLp,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
          ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    have hφ_eq : ∀ n, ENNReal.ofReal (‖(φ n).toLp (ENNReal.ofReal p) volume‖ ^ p) =
        ∫⁻ w, ‖(φ n) w‖ₑ ^ p := fun n => by
      have htoLp : (φ n).toLp (ENNReal.ofReal p) volume =
          ((φ n).memLp (ENNReal.ofReal p) volume).toLp (φ n) := by
        apply Lp.ext
        exact (SchwartzMap.coeFn_toLp (φ n) (ENNReal.ofReal p) volume).trans
          ((φ n).memLp (ENNReal.ofReal p) volume).coeFn_toLp.symm
      rw [htoLp]; exact hLp_eq ((φ n).memLp (ENNReal.ofReal p) volume)
    rw [hLp_eq hf] at hofR
    exact hofR.congr hφ_eq
  let Qpos := {q : ℚ // 0 < q}
  let : Encodable Qpos := Encodable.ofCountable Qpos
  let F : ℕ → Finset Qpos := fun N =>
    (Finset.range N).biUnion fun n => (Encodable.decode (α := Qpos) n).toFinset
  have hF_mono : Monotone F := fun m n hmn q hq => by
    simp only [F, Finset.mem_biUnion, Finset.mem_range, Option.mem_toFinset] at hq ⊢
    obtain ⟨k, hk, hdec⟩ := hq
    exact ⟨k, lt_of_lt_of_le hk hmn, hdec⟩
  have hF_cov : ∀ q : Qpos, ∃ N : ℕ, q ∈ F N := fun q =>
    ⟨Encodable.encode q + 1, by
      simp only [F, Finset.mem_biUnion, Finset.mem_range, Option.mem_toFinset]
      exact ⟨Encodable.encode q, Nat.lt_succ_self _, Encodable.encodek q⟩⟩
  have hfin_bound : ∀ N : ℕ,
      ∫⁻ z, (⨆ q ∈ F N, ‖beurlingTrunc (q.1 : ℝ) f z‖ₑ) ^ p ≤
        ENNReal.ofReal (beurlingMaxConst p) * ∫⁻ w, ‖f w‖ₑ ^ p := by
    intro N
    have hae_meas : ∀ n, AEMeasurable
        (fun z => (⨆ q ∈ F N, ‖beurlingTrunc (q.1 : ℝ) (φ n) z‖ₑ) ^ p) volume := fun n => by
      refine (AEMeasurable.biSup (F N : Set Qpos) (F N).countable_toSet fun q _ => ?_).pow_const p
      exact (eLpNorm_beurlingTrunc_two_le ((φ n).memLp 2 volume)
        (by exact_mod_cast q.2)).1.aestronglyMeasurable.eNorm
    have hpt_lim : ∀ z, Tendsto
        (fun n => (⨆ q ∈ F N, ‖beurlingTrunc (q.1 : ℝ) (φ n) z‖ₑ) ^ p) atTop
        (𝓝 ((⨆ q ∈ F N, ‖beurlingTrunc (q.1 : ℝ) f z‖ₑ) ^ p)) := by
      intro z
      refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
      induction (F N) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hsup_eq : ∀ g : ℂ → ℂ, (⨆ q ∈ insert a s, ‖beurlingTrunc (q.1 : ℝ) g z‖ₑ) =
            max ‖beurlingTrunc (a.1 : ℝ) g z‖ₑ (⨆ q ∈ s, ‖beurlingTrunc (q.1 : ℝ) g z‖ₑ) := by
          intro g
          refine le_antisymm ?_ ?_
          · refine iSup₂_le fun q hq => ?_
            rcases Finset.mem_insert.1 hq with rfl | hqs
            · exact le_max_left _ _
            · exact le_max_of_le_right
                (le_biSup (fun r : Qpos => ‖beurlingTrunc (r.1 : ℝ) g z‖ₑ) hqs)
          · refine max_le (le_biSup (fun r : Qpos => ‖beurlingTrunc (r.1 : ℝ) g z‖ₑ)
              (Finset.mem_insert_self a s)) ?_
            exact biSup_mono fun q hq => Finset.mem_insert_of_mem hq
        simp_rw [hsup_eq]
        have ha_lim : Tendsto (fun n => ‖beurlingTrunc (a.1 : ℝ) (φ n) z‖ₑ) atTop
            (𝓝 ‖beurlingTrunc (a.1 : ℝ) f z‖ₑ) :=
          (continuous_eNorm.tendsto _).comp
            (tendsto_beurlingTrunc_of_tendsto_Lp hp hf heLp (by exact_mod_cast a.2) z)
        exact ha_lim.max ih
    have hliminf_eq : ∀ z, (⨆ q ∈ F N, ‖beurlingTrunc (q.1 : ℝ) f z‖ₑ) ^ p =
        liminf (fun n => (⨆ q ∈ F N, ‖beurlingTrunc (q.1 : ℝ) (φ n) z‖ₑ) ^ p) atTop :=
      fun z => (hpt_lim z).liminf_eq.symm
    calc ∫⁻ z, (⨆ q ∈ F N, ‖beurlingTrunc (q.1 : ℝ) f z‖ₑ) ^ p
        = ∫⁻ z, liminf (fun n => (⨆ q ∈ F N, ‖beurlingTrunc (q.1 : ℝ) (φ n) z‖ₑ) ^ p) atTop :=
          lintegral_congr hliminf_eq
      _ ≤ liminf (fun n => ∫⁻ z, (⨆ q ∈ F N, ‖beurlingTrunc (q.1 : ℝ) (φ n) z‖ₑ) ^ p) atTop :=
          lintegral_liminf_le' hae_meas
      _ ≤ liminf (fun n => ENNReal.ofReal (beurlingMaxConst p) * ∫⁻ w, ‖(φ n) w‖ₑ ^ p) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          refine (lintegral_mono fun z => ENNReal.rpow_le_rpow ?_ hp0.le).trans
            (lintegral_rpow_beurlingMax_schwartz_le hp (φ n))
          exact iSup₂_le fun q _ =>
            le_iSup (fun r : Qpos => ‖beurlingTrunc (r.1 : ℝ) (φ n) z‖ₑ) q
      _ = ENNReal.ofReal (beurlingMaxConst p) * ∫⁻ w, ‖f w‖ₑ ^ p :=
          (ENNReal.Tendsto.const_mul hnorm_lim (Or.inr ENNReal.ofReal_ne_top)).liminf_eq
  have hmono_N : Monotone fun N : ℕ => fun z => (⨆ q ∈ F N, ‖beurlingTrunc (q.1 : ℝ) f z‖ₑ) ^ p :=
    fun m n hmn z => ENNReal.rpow_le_rpow (biSup_mono (hF_mono hmn)) hp0.le
  have hsup_N : ∀ z, beurlingMax f z ^ p =
      ⨆ N : ℕ, (⨆ q ∈ F N, ‖beurlingTrunc (q.1 : ℝ) f z‖ₑ) ^ p := by
    intro z
    have hinner : beurlingMax f z = ⨆ N : ℕ, ⨆ q ∈ F N, ‖beurlingTrunc (q.1 : ℝ) f z‖ₑ := by
      refine le_antisymm (iSup_le fun q => ?_) (iSup_le fun N => iSup₂_le fun q _ =>
        le_iSup (fun r : Qpos => ‖beurlingTrunc (r.1 : ℝ) f z‖ₑ) q)
      obtain ⟨N, hN⟩ := hF_cov q
      exact (le_biSup (fun r : Qpos => ‖beurlingTrunc (r.1 : ℝ) f z‖ₑ) hN).trans
        (le_iSup (fun N => ⨆ q ∈ F N, ‖beurlingTrunc (q.1 : ℝ) f z‖ₑ) N)
    rw [hinner]
    refine le_antisymm ?_ (iSup_le fun N => ENNReal.rpow_le_rpow
      (le_iSup (fun N => ⨆ q ∈ F N, ‖beurlingTrunc (q.1 : ℝ) f z‖ₑ) N) hp0.le)
    have hle : ∀ N : ℕ, ⨆ q ∈ F N, ‖beurlingTrunc (q.1 : ℝ) f z‖ₑ ≤
        (⨆ N : ℕ, (⨆ q ∈ F N, ‖beurlingTrunc (q.1 : ℝ) f z‖ₑ) ^ p) ^ (1 / p) := fun N => by
      have h1 := le_iSup (fun N : ℕ => (⨆ q ∈ F N, ‖beurlingTrunc (q.1 : ℝ) f z‖ₑ) ^ p) N
      have h2 := ENNReal.rpow_le_rpow h1 (by positivity : 0 ≤ 1 / p)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h2
    have h3 := ENNReal.rpow_le_rpow (iSup_le hle) hp0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h3
  have hae_N : ∀ N : ℕ, AEMeasurable
      (fun z => (⨆ q ∈ F N, ‖beurlingTrunc (q.1 : ℝ) f z‖ₑ) ^ p) volume := fun N =>
    (AEMeasurable.biSup (F N : Set Qpos) (F N).countable_toSet fun q _ =>
      (aestronglyMeasurable_beurlingTrunc_of_memLp hp hf (by exact_mod_cast q.2)).eNorm).pow_const p
  rw [lintegral_congr hsup_N,
    lintegral_iSup' hae_N (Eventually.of_forall fun z m n hmn => hmono_N hmn z)]
  exact iSup_le hfin_bound

private lemma ae_tendsto_beurlingTrunc_schwartz (φ : 𝓢(ℂ, ℂ)) :
    ∀ᵐ z, Tendsto (fun ε : ℝ => beurlingTrunc ε φ z) (𝓝[Ioi 0] 0)
      (𝓝 ((beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z)) := by
  have hseq_tendsto : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[Ioi 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n => show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  have ht := (tendsto_eLpNorm_beurlingTrunc_sub_beurlingL2_of_schwartz φ).comp hseq_tendsto
  have htm := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) ht
  obtain ⟨ns, hns_mono, hns_ae⟩ := htm.exists_seq_tendsto_ae
  filter_upwards [hns_ae] with z hz
  obtain ⟨L, hL⟩ := tendsto_beurlingTrunc_of_schwartz φ z
  have hL_sub : Tendsto (fun k : ℕ => beurlingTrunc (1 / ((ns k : ℝ) + 1)) φ z) atTop (𝓝 L) :=
    hL.comp (hseq_tendsto.comp hns_mono.tendsto_atTop)
  have hLeq : L = (beurlingL2 (φ.toLp 2 volume) : ℂ → ℂ) z := tendsto_nhds_unique hL_sub hz
  rwa [hLeq] at hL

private theorem ae_tendsto_beurlingTrunc {p : ℝ} (hp : 1 < p)
    {f : ℂ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    letI := fact_one_le_ofReal hp
    ∀ᵐ z, Tendsto (fun ε : ℝ => beurlingTrunc ε f z) (𝓝[Ioi 0] 0)
      (𝓝 ((beurlingLp p hp (hf.toLp f) : ℂ → ℂ) z)) := by
  let := fact_one_le_ofReal hp
  have hp0 : 0 < p := by linarith
  set u : ℂ → ℂ := (beurlingLp p hp (hf.toLp f) : ℂ → ℂ) with hudef
  let err : ℂ → ℝ≥0∞ := fun z =>
    ⨅ n : ℕ, ⨆ q : {q : ℚ // 0 < q ∧ (q : ℝ) < 1 / ((n : ℝ) + 1)},
      ‖beurlingTrunc (q.1 : ℝ) f z - u z‖ₑ
  have hK_nonneg : 0 ≤ beurlingMaxConst p := beurlingMaxConst_nonneg hp
  have herr_le : ∀ φ : 𝓢(ℂ, ℂ),
      ∫⁻ z, err z ^ p ≤
        ENNReal.ofReal (2 ^ p * (beurlingMaxConst p + beurlingLpConst p ^ p)) *
          ∫⁻ w, ‖f w - φ w‖ₑ ^ p := by
    intro φ
    have hpt : ∀ᵐ z, err z ≤
        beurlingMax (f - ⇑φ) z +
          ‖(beurlingLp p hp (φ.toLp (ENNReal.ofReal p) volume - hf.toLp f) : ℂ → ℂ) z‖ₑ := by
      have hsch_lim := ae_tendsto_beurlingTrunc_schwartz φ
      have hsch_eq := beurlingLp_schwartz hp φ
      have hsub_lp := Lp.coeFn_sub (beurlingLp p hp (φ.toLp (ENNReal.ofReal p) volume))
        (beurlingLp p hp (hf.toLp f))
      rw [← map_sub] at hsub_lp
      filter_upwards [hsch_lim, hsch_eq, hsub_lp] with z hz_lim hz_eq hz_sub
      set vφ : ℂ := (beurlingLp p hp (φ.toLp (ENNReal.ofReal p) volume) : ℂ → ℂ) z
      have hlim_vφ : Tendsto (fun ε : ℝ => beurlingTrunc ε φ z) (𝓝[Ioi 0] 0) (𝓝 vφ) := by
        rwa [← hz_eq] at hz_lim
      have hdiff_trunc : ∀ q : ℚ, 0 < q →
          beurlingTrunc (q : ℝ) f z - beurlingTrunc (q : ℝ) φ z =
            beurlingTrunc (q : ℝ) (f - ⇑φ) z := fun q hq => by
        have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
        have h1 := integrableOn_beurlingTrunc_of_memLp hp.le hf hq' z
        have h2 := integrableOn_beurlingTrunc_of_memLp hp.le
          (φ.memLp (ENNReal.ofReal p) volume) hq' z
        simp only [beurlingTrunc]
        rw [← mul_sub, ← integral_sub h1 h2]
        congr 1; refine setIntegral_congr_fun (measurableSet_gt_norm_sub z (q : ℝ)) fun w _ => by
          simp only [Pi.sub_apply]; ring
      have hbound_eps : ∀ δ : ℝ, 0 < δ → err z ≤
          beurlingMax (f - ⇑φ) z +
            ‖(beurlingLp p hp (φ.toLp (ENNReal.ofReal p) volume - hf.toLp f) : ℂ → ℂ) z‖ₑ +
            ENNReal.ofReal δ := by
        intro δ hδ
        have hopen : ∀ᶠ ε in 𝓝[Ioi 0] 0, dist (beurlingTrunc ε φ z) vφ < δ :=
          Metric.tendsto_nhds.1 hlim_vφ δ hδ
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hopen
        obtain ⟨r, hr, hr_spec⟩ := hopen
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
        refine (iInf_le _ N).trans (iSup_le fun ⟨q, hq_pos, hq_lt⟩ => ?_)
        have hq_r : 0 < (q : ℝ) := by exact_mod_cast hq_pos
        have hq_dist : dist (q : ℝ) 0 < r := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hq_r]; exact hq_lt.trans hN
        have hmid : ‖beurlingTrunc (q : ℝ) φ z - vφ‖ₑ ≤ ENNReal.ofReal δ := by
          rw [eNorm_eq_ofReal_norm]
          have hd := hr_spec hq_dist hq_r
          rw [dist_eq_norm] at hd
          exact ENNReal.ofReal_le_ofReal hd.le
        have htri : beurlingTrunc (q : ℝ) f z - u z =
            beurlingTrunc (q : ℝ) (f - ⇑φ) z + (beurlingTrunc (q : ℝ) φ z - vφ) +
              (vφ - u z) := by
          rw [← hdiff_trunc q hq_pos]; ring
        have h1 : ‖beurlingTrunc (q : ℝ) (f - ⇑φ) z‖ₑ ≤ beurlingMax (f - ⇑φ) z :=
          le_iSup (fun r : {q : ℚ // 0 < q} => ‖beurlingTrunc (r.1 : ℝ) (f - ⇑φ) z‖ₑ) ⟨q, hq_pos⟩
        have h3 : ‖vφ - u z‖ₑ =
            ‖(beurlingLp p hp (φ.toLp (ENNReal.ofReal p) volume - hf.toLp f) : ℂ → ℂ) z‖ₑ := by
          simp only [Pi.sub_apply] at hz_sub
          rw [hz_sub]
        rw [htri]
        calc ‖beurlingTrunc (q : ℝ) (f - ⇑φ) z + (beurlingTrunc (q : ℝ) φ z - vφ) +
              (vφ - u z)‖ₑ
            ≤ ‖beurlingTrunc (q : ℝ) (f - ⇑φ) z‖ₑ + ‖beurlingTrunc (q : ℝ) φ z - vφ‖ₑ +
                ‖vφ - u z‖ₑ :=
              (eNorm_add_le _ _).trans (add_le_add (eNorm_add_le _ _) le_rfl)
          _ ≤ beurlingMax (f - ⇑φ) z + ENNReal.ofReal δ +
                ‖(beurlingLp p hp (φ.toLp (ENNReal.ofReal p) volume - hf.toLp f) : ℂ → ℂ) z‖ₑ :=
              add_le_add (add_le_add h1 hmid) (le_of_eq h3)
          _ = beurlingMax (f - ⇑φ) z +
                ‖(beurlingLp p hp (φ.toLp (ENNReal.ofReal p) volume - hf.toLp f) : ℂ → ℂ) z‖ₑ +
                ENNReal.ofReal δ := by ring
      have htend : Tendsto (fun n : ℕ =>
          beurlingMax (f - ⇑φ) z +
            ‖(beurlingLp p hp (φ.toLp (ENNReal.ofReal p) volume - hf.toLp f) : ℂ → ℂ) z‖ₑ +
            ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop
          (𝓝 (beurlingMax (f - ⇑φ) z +
            ‖(beurlingLp p hp (φ.toLp (ENNReal.ofReal p) volume - hf.toLp f) : ℂ → ℂ) z‖ₑ)) := by
        have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
          have h := (ENNReal.continuous_ofReal.tendsto 0).comp
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa [Function.comp_def] using h
        simpa using tendsto_const_nhds.add h0
      exact ge_of_tendsto' htend fun n => hbound_eps (1 / ((n : ℝ) + 1)) (by positivity)
    have hLp_diff : ∫⁻ z,
        ‖(beurlingLp p hp (φ.toLp (ENNReal.ofReal p) volume - hf.toLp f) : ℂ → ℂ) z‖ₑ ^ p ≤
        ENNReal.ofReal (beurlingLpConst p ^ p) * ∫⁻ w, ‖f w - φ w‖ₑ ^ p := by
      have hb := eLpNorm_beurlingLp_le hp (φ.toLp (ENNReal.ofReal p) volume - hf.toLp f)
      have hcongr : eLpNorm ((φ.toLp (ENNReal.ofReal p) volume - hf.toLp f :
          Lp (α := ℂ) ℂ (ENNReal.ofReal p) volume) : ℂ → ℂ) (ENNReal.ofReal p) volume =
          eLpNorm (f - ⇑φ) (ENNReal.ofReal p) volume := by
        rw [← eLpNorm_neg (f - ⇑φ), neg_sub]
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (φ.toLp (ENNReal.ofReal p) volume) (hf.toLp f),
          SchwartzMap.coeFn_toLp φ (ENNReal.ofReal p) volume, hf.coeFn_toLp] with w hsub h1 h2
        simp only [Pi.sub_apply] at hsub ⊢; rw [hsub, h1, h2]
      rw [hcongr,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
          ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable _),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
          ENNReal.ofReal_ne_top (hf.sub (φ.memLp (ENNReal.ofReal p) volume)).aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le] at hb
      have hpow := ENNReal.rpow_le_rpow hb hp0.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (beurlingLpConst_nonneg hp) hp0.le] at hpow
      exact hpow
    have hmax_meas : AEMeasurable (fun z => beurlingMax (f - ⇑φ) z ^ p) volume :=
      (AEMeasurable.iSup fun q : {q : ℚ // 0 < q} =>
        (aestronglyMeasurable_beurlingTrunc_of_memLp hp
          (hf.sub (φ.memLp (ENNReal.ofReal p) volume)) (by exact_mod_cast q.2)).eNorm).pow_const p
    calc ∫⁻ z, err z ^ p
        ≤ ∫⁻ z, ENNReal.ofReal (2 ^ p) *
            (beurlingMax (f - ⇑φ) z ^ p +
              ‖(beurlingLp p hp (φ.toLp (ENNReal.ofReal p) volume - hf.toLp f) : ℂ → ℂ)
                z‖ₑ ^ p) := by
          refine lintegral_mono_ae (hpt.mono fun z hz => ?_)
          exact (ENNReal.rpow_le_rpow hz hp0.le).trans (lintegral_rpow_add_le hp0)
      _ = ENNReal.ofReal (2 ^ p) *
            ((∫⁻ z, beurlingMax (f - ⇑φ) z ^ p) +
              ∫⁻ z, ‖(beurlingLp p hp (φ.toLp (ENNReal.ofReal p) volume - hf.toLp f) : ℂ → ℂ)
                z‖ₑ ^ p) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hmax_meas]
      _ ≤ ENNReal.ofReal (2 ^ p) *
            (ENNReal.ofReal (beurlingMaxConst p) * (∫⁻ w, ‖f w - φ w‖ₑ ^ p) +
              ENNReal.ofReal (beurlingLpConst p ^ p) * ∫⁻ w, ‖f w - φ w‖ₑ ^ p) := by
          gcongr
          exact lintegral_rpow_beurlingMax_le hp (hf.sub (φ.memLp (ENNReal.ofReal p) volume))
      _ = ENNReal.ofReal (2 ^ p * (beurlingMaxConst p + beurlingLpConst p ^ p)) *
            ∫⁻ w, ‖f w - φ w‖ₑ ^ p := by
          have hCB := beurlingLpConst_nonneg hp
          rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_add hK_nonneg (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
  obtain ⟨φ, hφ_lim⟩ := exists_schwartz_tendsto_Lp (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top
    (hf.toLp f)
  have hdiff_lim : Tendsto (fun n => ∫⁻ w, ‖f w - (φ n) w‖ₑ ^ p) atTop (𝓝 0) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim
    have hpow : Tendsto (fun n => ‖(φ n).toLp (ENNReal.ofReal p) volume - hf.toLp f‖ ^ p)
        atTop (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 p (Or.inr hp0.le)).tendsto.comp h1
      simpa [Function.comp_def, Real.zero_rpow hp0.ne'] using h
    have hofR := (ENNReal.continuous_ofReal.tendsto 0).comp hpow
    rw [ENNReal.ofReal_zero] at hofR
    refine hofR.congr fun n => ?_
    rw [Function.comp_apply, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    have hcongr : eLpNorm (((φ n).toLp (ENNReal.ofReal p) volume - hf.toLp f :
        Lp (α := ℂ) ℂ (ENNReal.ofReal p) volume) : ℂ → ℂ) (ENNReal.ofReal p) volume =
        eLpNorm (f - ⇑(φ n)) (ENNReal.ofReal p) volume := by
      rw [← eLpNorm_neg (f - ⇑(φ n)), neg_sub]
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((φ n).toLp (ENNReal.ofReal p) volume) (hf.toLp f),
        SchwartzMap.coeFn_toLp (φ n) (ENNReal.ofReal p) volume, hf.coeFn_toLp] with w hsub h1 h2
      simp only [Pi.sub_apply] at hsub ⊢; rw [hsub, h1, h2]
    rw [hcongr,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
        ENNReal.ofReal_ne_top (hf.sub ((φ n).memLp (ENNReal.ofReal p) volume)).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
    rfl
  have herr_int0 : ∫⁻ z, err z ^ p = 0 := by
    have ht0 : Tendsto (fun n =>
        ENNReal.ofReal (2 ^ p * (beurlingMaxConst p + beurlingLpConst p ^ p)) *
        ∫⁻ w, ‖f w - (φ n) w‖ₑ ^ p) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hdiff_lim (Or.inr ENNReal.ofReal_ne_top)
    exact le_antisymm (ge_of_tendsto' ht0 fun n => herr_le (φ n)) zero_le
  have herr_meas : AEMeasurable err volume :=
    AEMeasurable.iInf fun n => AEMeasurable.iSup fun q =>
      ((aestronglyMeasurable_beurlingTrunc_of_memLp hp hf (by exact_mod_cast q.2.1)).sub
        (Lp.aestronglyMeasurable _)).eNorm
  have herr_ae0 : ∀ᵐ z, err z = 0 := by
    have h0 := (lintegral_eq_zero_iff' (herr_meas.pow_const p)).1 herr_int0
    filter_upwards [h0] with z hz
    by_contra hne
    have hpos : 0 < err z ^ p := ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hne) hp0.le
    rw [hz] at hpos; exact lt_irrefl _ hpos
  filter_upwards [herr_ae0] with z hz
  rw [Metric.tendsto_nhds]
  intro η hη
  have hlt : err z < ENNReal.ofReal (η / 2) := by
    rw [hz]; exact ENNReal.ofReal_pos.2 (half_pos hη)
  simp only [err, iInf_lt_iff] at hlt
  obtain ⟨N, hN⟩ := hlt
  have hq_le : ∀ q : ℚ, 0 < q → (q : ℝ) < 1 / ((N : ℝ) + 1) →
      ‖beurlingTrunc (q : ℝ) f z - u z‖ ≤ η / 2 := by
    intro q hq0 hqN
    have hle : ‖beurlingTrunc (q : ℝ) f z - u z‖ₑ ≤ ENNReal.ofReal (η / 2) :=
      (le_iSup (fun r : {q : ℚ // 0 < q ∧ (q : ℝ) < 1 / ((N : ℝ) + 1)} =>
        ‖beurlingTrunc (r.1 : ℝ) f z - u z‖ₑ) ⟨q, hq0, hqN⟩).trans hN.le
    rwa [eNorm_eq_ofReal_norm, ENNReal.ofReal_le_ofReal_iff (half_pos hη).le] at hle
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun ε hε_dist hε_pos => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_dist
  have hcont := continuousOn_beurlingTrunc_of_memLp hp.le hf z
  choose q hq_gt hq_lt using fun k : ℕ =>
    exists_rat_btwn (show ε < min (1 / ((N : ℝ) + 1)) (ε + 1 / ((k : ℝ) + 1)) from
      lt_min hε_dist (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]))
  have hq_tend : Tendsto (fun k : ℕ => (q k : ℝ)) atTop (𝓝[Ioi 0] ε) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun k => hε_pos.trans (hq_gt k))
    have hdiff : Tendsto (fun k : ℕ => (q k : ℝ) - ε) atTop (𝓝 0) :=
      squeeze_zero_norm'
        (Eventually.of_forall fun k => by
          rw [Real.norm_of_nonneg (sub_nonneg.2 (hq_gt k).le)]
          linarith [(hq_lt k).trans_le (min_le_right _ _)])
        tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (hdiff.add_const ε)
  have ht_val : Tendsto (fun k : ℕ => ‖beurlingTrunc (q k : ℝ) f z - u z‖) atTop
      (𝓝 ‖beurlingTrunc ε f z - u z‖) :=
    (((hcont ε hε_pos).tendsto.comp hq_tend).sub tendsto_const_nhds).norm
  have hle_half : ‖beurlingTrunc ε f z - u z‖ ≤ η / 2 :=
    le_of_tendsto' ht_val fun k => hq_le (q k) (by exact_mod_cast hε_pos.trans (hq_gt k))
      ((hq_lt k).trans_le (min_le_left _ _))
  rw [dist_eq_norm]
  linarith

private theorem beurlingTransform_ae_eq_beurlingLp {p : ℝ} (hp : 1 < p)
    {f : ℂ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    letI := fact_one_le_ofReal hp
    beurlingTransform f =ᵐ[volume] (beurlingLp p hp (hf.toLp f) : ℂ → ℂ) := by
  let := fact_one_le_ofReal hp
  filter_upwards [ae_tendsto_beurlingTrunc hp hf] with z hz
  exact hz.limUnder_eq

private theorem beurlingTransform_ae_eq_beurlingL2 {f : ℂ → ℂ} (hf : MemLp f 2 volume) :
    beurlingTransform f =ᵐ[volume] (beurlingL2 (hf.toLp f) : ℂ → ℂ) := by
  have hp2 : (1 : ℝ) < 2 := by norm_num
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hcast : ∀ g : ℂ → ℂ, eLpNorm g (ENNReal.ofReal 2) volume = eLpNorm g 2 volume :=
    fun g => by rw [h2]
  have hf' : MemLp f (ENNReal.ofReal 2) volume := by rwa [h2]
  have h1 := beurlingTransform_ae_eq_beurlingLp hp2 hf'
  let := fact_one_le_ofReal hp2
  have heq : (beurlingLp 2 hp2 (hf'.toLp f) : ℂ → ℂ) =ᵐ[volume]
      (beurlingL2 (hf.toLp f) : ℂ → ℂ) := by
    obtain ⟨φ, hφ_lim⟩ := exists_schwartz_tendsto_Lp (p := 2) (by norm_num) (hf.toLp f)
    have hφ_lim' : Tendsto (fun n => (φ n).toLp (ENNReal.ofReal 2) volume) atTop
        (𝓝 (hf'.toLp f)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at hφ_lim ⊢
      refine hφ_lim.congr fun n => ?_
      rw [Lp.norm_def, Lp.norm_def, hcast]
      refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
      filter_upwards [Lp.coeFn_sub ((φ n).toLp 2 volume) (hf.toLp f),
        Lp.coeFn_sub ((φ n).toLp (ENNReal.ofReal 2) volume) (hf'.toLp f),
        SchwartzMap.coeFn_toLp (φ n) 2 volume,
        SchwartzMap.coeFn_toLp (φ n) (ENNReal.ofReal 2) volume,
        hf.coeFn_toLp, hf'.coeFn_toLp] with z a1 a2 b1 b2 c1 c2
      simp only [Pi.sub_apply] at a1 a2
      rw [a1, a2, b1, b2, c1, c2]
    have hB1 : Tendsto (fun n => beurlingLp 2 hp2 ((φ n).toLp (ENNReal.ofReal 2) volume)) atTop
        (𝓝 (beurlingLp 2 hp2 (hf'.toLp f))) :=
      (beurlingLp 2 hp2).continuous.tendsto _ |>.comp hφ_lim'
    have hB2 : Tendsto (fun n => beurlingL2 ((φ n).toLp 2 volume)) atTop
        (𝓝 (beurlingL2 (hf.toLp f))) :=
      beurlingL2.continuous.tendsto _ |>.comp hφ_lim
    have hdist0 : eLpNorm (fun z => (beurlingLp 2 hp2 (hf'.toLp f) : ℂ → ℂ) z -
        (beurlingL2 (hf.toLp f) : ℂ → ℂ) z) 2 volume = 0 := by
      have hbound : ∀ n, eLpNorm (fun z => (beurlingLp 2 hp2 (hf'.toLp f) : ℂ → ℂ) z -
          (beurlingL2 (hf.toLp f) : ℂ → ℂ) z) 2 volume ≤
          eLpNorm (((beurlingLp 2 hp2 (hf'.toLp f) -
            beurlingLp 2 hp2 ((φ n).toLp (ENNReal.ofReal 2) volume) :
              Lp (α := ℂ) ℂ (ENNReal.ofReal 2) volume) : ℂ → ℂ)) 2 volume +
          eLpNorm (((beurlingL2 ((φ n).toLp 2 volume) - beurlingL2 (hf.toLp f) :
            Lp (α := ℂ) ℂ 2 volume) : ℂ → ℂ)) 2 volume := by
        intro n
        have hae : (fun z => (beurlingLp 2 hp2 (hf'.toLp f) : ℂ → ℂ) z -
            (beurlingL2 (hf.toLp f) : ℂ → ℂ) z) =ᵐ[volume]
            (((beurlingLp 2 hp2 (hf'.toLp f) -
              beurlingLp 2 hp2 ((φ n).toLp (ENNReal.ofReal 2) volume) :
                Lp (α := ℂ) ℂ (ENNReal.ofReal 2) volume) : ℂ → ℂ) +
            ((beurlingL2 ((φ n).toLp 2 volume) - beurlingL2 (hf.toLp f) :
              Lp (α := ℂ) ℂ 2 volume) : ℂ → ℂ)) := by
          filter_upwards [Lp.coeFn_sub (beurlingLp 2 hp2 (hf'.toLp f))
              (beurlingLp 2 hp2 ((φ n).toLp (ENNReal.ofReal 2) volume)),
            Lp.coeFn_sub (beurlingL2 ((φ n).toLp 2 volume)) (beurlingL2 (hf.toLp f)),
            beurlingLp_schwartz hp2 (φ n)] with z h1 h2 h3
          simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
          rw [h1, h2, h3]; ring
        rw [eLpNorm_congr_ae hae]
        exact eLpNorm_add_le (by norm_num)
      have ht1 : Tendsto (fun n => eLpNorm (((beurlingLp 2 hp2 (hf'.toLp f) -
          beurlingLp 2 hp2 ((φ n).toLp (ENNReal.ofReal 2) volume) :
            Lp (α := ℂ) ℂ (ENNReal.ofReal 2) volume) : ℂ → ℂ)) 2 volume) atTop (𝓝 0) := by
        have h := tendsto_iff_norm_sub_tendsto_zero.mp hB1
        have hof := (ENNReal.continuous_ofReal.tendsto 0).comp h
        rw [ENNReal.ofReal_zero] at hof
        refine hof.congr fun n => ?_
        rw [Function.comp_apply, norm_sub_rev, Lp.norm_def,
          ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), hcast]
      have ht2 : Tendsto (fun n => eLpNorm (((beurlingL2 ((φ n).toLp 2 volume) -
          beurlingL2 (hf.toLp f) : Lp (α := ℂ) ℂ 2 volume) : ℂ → ℂ)) 2 volume) atTop (𝓝 0) := by
        have h := tendsto_iff_norm_sub_tendsto_zero.mp hB2
        have hof := (ENNReal.continuous_ofReal.tendsto 0).comp h
        rw [ENNReal.ofReal_zero] at hof
        refine hof.congr fun n => ?_
        rw [Function.comp_apply, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      have ht := ht1.add ht2
      rw [add_zero] at ht
      exact le_antisymm (ge_of_tendsto' ht hbound) zero_le
    have hae0 := (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).1 hdist0
    filter_upwards [hae0] with z hz
    exact sub_eq_zero.1 hz
  exact h1.trans heq

private theorem isBound_beurlingLpConst {p : ℝ} (hp : 1 < p) :
    IsBound p (beurlingLpConst p) := by
  intro f hf_meas
  by_cases hmem : MemLp f (ENNReal.ofReal p) volume
  · let := fact_one_le_ofReal hp
    rw [eLpNorm_congr_ae (beurlingTransform_ae_eq_beurlingLp hp hmem)]
    exact (eLpNorm_beurlingLp_le hp (hmem.toLp f)).trans
      (mul_le_mul_of_nonneg_left (le_of_eq (eLpNorm_congr_ae hmem.coeFn_toLp)) zero_le)
  · have htop : eLpNorm f (ENNReal.ofReal p) volume = ∞ := by
      rw [MemLp, lt_top_iff_ne_top, not_not] at hmem; exact hmem
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (beurlingLpConst_pos hp)).ne']
    exact le_top

/-- The Beurling--Ahlfors transform has admissible `L²` bound `1`. -/
public theorem isBound_two_one : IsBound 2 1 := by
  have h := isBound_beurlingLpConst (p := 2) (by norm_num)
  have h1 : beurlingLpConst 2 = 1 := by simp [beurlingLpConst]
  rwa [h1] at h

/-- For every `p > 1`, the Beurling--Ahlfors transform has a finite admissible `L^p` bound. -/
public theorem exists_isBound {p : ℝ} (hp : 1 < p) : ∃ C : ℝ, 0 ≤ C ∧ IsBound p C :=
  ⟨beurlingLpConst p, beurlingLpConst_nonneg hp, isBound_beurlingLpConst hp⟩

/-! ### Section 5: Wirtinger--Beurling identity, Lehto's sharp lower bound, and `L²` norm -/

private noncomputable def wirtingerZ (g : ℂ → ℂ) (w : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ g w 1 - Complex.I * fderiv ℝ g w Complex.I)

private noncomputable def wirtingerZBar (g : ℂ → ℂ) (w : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ g w 1 + Complex.I * fderiv ℝ g w Complex.I)

private noncomputable def evalCLM (v : ℂ) : (ℂ →L[ℝ] ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun L => L v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ‖v‖ (fun L => (L.le_opNorm v).trans_eq (mul_comm _ _))

private theorem beurlingTransform_wirtinger {g : ℂ → ℂ} (hg : Integrable g volume)
    (hdiff : Differentiable ℝ g) (hg' : Integrable (fderiv ℝ g) volume)
    (hdz2 : MemLp (wirtingerZ g) 2 volume) (hdzb2 : MemLp (wirtingerZBar g) 2 volume) :
    beurlingTransform (wirtingerZBar g) =ᵐ[volume] wirtingerZ g := by
  have hdv : ∀ v : ℂ, Integrable (fun w => fderiv ℝ g w v) volume := fun v =>
    (evalCLM v).integrable_comp hg'
  have hF_v : ∀ (v ξ : ℂ),
      𝓕 (fun w => fderiv ℝ g w v) ξ =
        (2 * Real.pi * Complex.I * (inner ℝ ξ v : ℂ)) * 𝓕 g ξ := by
    intro v ξ
    have hcomm : 𝓕 (fun w => fderiv ℝ g w v) ξ = (𝓕 (fderiv ℝ g) ξ) v := by
      rw [Real.fourier_eq, Real.fourier_eq]
      have hint_char : Integrable (fun w => Real.fourierChar (-inner ℝ w ξ) • fderiv ℝ g w)
          volume := by
        refine hg'.norm.mono' ?_ ?_
        · exact ((Real.continuous_fourierChar.comp
            (continuous_id.inner continuous_const).neg).aestronglyMeasurable).smul
            hg'.aestronglyMeasurable
        · exact Eventually.of_forall fun w => by
            rw [Circle.norm_smul]
      have hc := (evalCLM v).integral_comp_comm hint_char
      refine (integral_congr_ae (Eventually.of_forall fun w => ?_)).trans hc
      change Real.fourierChar (-inner ℝ w ξ) • (evalCLM v (fderiv ℝ g w)) =
        evalCLM v (Real.fourierChar (-inner ℝ w ξ) • fderiv ℝ g w)
      exact ((evalCLM v).map_smul (Real.fourierChar (-inner ℝ w ξ) : ℂ) (fderiv ℝ g w)).symm
    rw [hcomm, Real.fourier_fderiv hg hdiff hg']
    simp only [VectorFourier.fourierSMulRight_apply, neg_apply, innerSL_apply_apply ℝ,
      Complex.real_smul, smul_eq_mul, Complex.ofReal_neg]
    ring
  have hinner1 : ∀ ξ : ℂ, inner ℝ ξ (1 : ℂ) = ξ.re := fun ξ => by
    rw [Complex.inner]; simp
  have hinnerI : ∀ ξ : ℂ, inner ℝ ξ Complex.I = ξ.im := fun ξ => by
    rw [Complex.inner]; simp
  have hdz1 : Integrable (wirtingerZ g) volume :=
    ((hdv 1).sub ((hdv Complex.I).const_mul Complex.I)).const_mul (1 / 2 : ℂ)
  have hdzb1 : Integrable (wirtingerZBar g) volume :=
    ((hdv 1).add ((hdv Complex.I).const_mul Complex.I)).const_mul (1 / 2 : ℂ)
  have hF_lin : ∀ {a b : ℂ → ℂ} (ha : Integrable a volume) (hb : Integrable b volume)
      (c₁ c₂ : ℂ) (ξ : ℂ),
      𝓕 (fun w => c₁ * a w + c₂ * b w) ξ = c₁ * 𝓕 a ξ + c₂ * 𝓕 b ξ := by
    intro a b ha hb c₁ c₂ ξ
    have hca : Integrable (fun w => Real.fourierChar (-inner ℝ w ξ) • (c₁ * a w)) volume := by
      refine (ha.const_mul c₁).norm.mono' ?_
        (Eventually.of_forall fun w => by rw [Circle.norm_smul])
      exact ((Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const).neg).aestronglyMeasurable).smul
        (ha.const_mul c₁).aestronglyMeasurable
    have hcb : Integrable (fun w => Real.fourierChar (-inner ℝ w ξ) • (c₂ * b w)) volume := by
      refine (hb.const_mul c₂).norm.mono' ?_
        (Eventually.of_forall fun w => by rw [Circle.norm_smul])
      exact ((Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const).neg).aestronglyMeasurable).smul
        (hb.const_mul c₂).aestronglyMeasurable
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
    have hrew : (fun w => Real.fourierChar (-inner ℝ w ξ) • (c₁ * a w + c₂ * b w)) =
        fun w => Real.fourierChar (-inner ℝ w ξ) • (c₁ * a w) +
          Real.fourierChar (-inner ℝ w ξ) • (c₂ * b w) := by ext w; rw [smul_add]
    rw [hrew, integral_add hca hcb]
    have hs : ∀ (c : ℂ) (f : ℂ → ℂ),
        ∫ w, Real.fourierChar (-inner ℝ w ξ) • (c * f w) =
          c * ∫ w, Real.fourierChar (-inner ℝ w ξ) • f w := fun c f => by
      rw [← integral_const_mul]
      congr 1; ext w
      simp only [Circle.smul_def, smul_eq_mul]; ring
    rw [hs c₁ a, hs c₂ b]
  have hF_dz : ∀ ξ : ℂ,
      𝓕 (wirtingerZ g) ξ = (Real.pi * Complex.I * starRingEnd ℂ ξ) * 𝓕 g ξ := by
    intro ξ
    have heq : wirtingerZ g =
        fun w => (1 / 2 : ℂ) * fderiv ℝ g w 1 + (-(1 / 2 : ℂ) * Complex.I) *
          fderiv ℝ g w Complex.I := by ext w; simp [wirtingerZ]; ring
    rw [heq, hF_lin (hdv 1) (hdv Complex.I), hF_v 1 ξ, hF_v Complex.I ξ, hinner1, hinnerI]
    have hconj : starRingEnd ℂ ξ = (ξ.re : ℂ) - Complex.I * (ξ.im : ℂ) := by
      apply Complex.ext <;> simp
    rw [hconj]; ring
  have hF_dzb : ∀ ξ : ℂ,
      𝓕 (wirtingerZBar g) ξ = (Real.pi * Complex.I * ξ) * 𝓕 g ξ := by
    intro ξ
    have heq : wirtingerZBar g =
        fun w => (1 / 2 : ℂ) * fderiv ℝ g w 1 + ((1 / 2 : ℂ) * Complex.I) *
          fderiv ℝ g w Complex.I := by ext w; simp [wirtingerZBar]; ring
    rw [heq, hF_lin (hdv 1) (hdv Complex.I), hF_v 1 ξ, hF_v Complex.I ξ, hinner1, hinnerI]
    have hxi : Real.pi * Complex.I * ξ =
        Real.pi * Complex.I * ((ξ.re : ℂ) + Complex.I * (ξ.im : ℂ)) := by
      congr 1; apply Complex.ext <;> simp
    rw [hxi]; ring
  have hFL2 : 𝓕 (beurlingL2 (hdzb2.toLp (wirtingerZBar g))) = 𝓕 (hdz2.toLp (wirtingerZ g)) := by
    apply Lp.ext
    have hne0 : ∀ᵐ ξ : ℂ ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [fourier_beurlingL2_coeFn (hdzb2.toLp (wirtingerZBar g)),
      fourier_toLp_two_ae_eq_fourier hdzb1 hdzb2,
      fourier_toLp_two_ae_eq_fourier hdz1 hdz2, hne0] with ξ h1 h2 h3 hξ
    rw [h1, h2, h3, hF_dzb, hF_dz]
    simp only [beurlingMult, hξ, ↓reduceIte]
    field_simp
  have hL2_eq : beurlingL2 (hdzb2.toLp (wirtingerZBar g)) = hdz2.toLp (wirtingerZ g) :=
    (Lp.fourierTransformₗᵢ ℂ ℂ).injective hFL2
  filter_upwards [beurlingTransform_ae_eq_beurlingL2 hdzb2, hdz2.coeFn_toLp] with z hz1 hz2
  rw [hz1, hL2_eq, hz2]

private lemma integrable_norm_rpow_mul_exp_neg_sq {s : ℝ} (hs : 0 ≤ s) {c : ℝ} (hc : 0 < c) :
    Integrable (fun w : ℂ => ‖w‖ ^ s * Real.exp (-c * ‖w‖ ^ 2)) volume := by
  set k : ℕ := Nat.ceil (s / 2) + 2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge : s / 2 + 2 ≤ (k : ℝ) := by
    have := Nat.le_ceil (s / 2)
    push_cast [k]; linarith
  have hexp_bound : ∀ r : ℝ, 0 < r →
      Real.exp (-c * r ^ 2) ≤ ((k : ℝ) / c) ^ k * r ^ (-(2 * (k : ℝ))) := by
    intro r hr
    have h1 : c * r ^ 2 / (k : ℝ) ≤ Real.exp (c * r ^ 2 / (k : ℝ)) := by
      linarith [Real.add_one_le_exp (c * r ^ 2 / (k : ℝ))]
    have hpow : (c * r ^ 2 / (k : ℝ)) ^ k ≤ Real.exp (c * r ^ 2) := by
      calc (c * r ^ 2 / (k : ℝ)) ^ k
          ≤ (Real.exp (c * r ^ 2 / (k : ℝ))) ^ k :=
            pow_le_pow_left₀ (by positivity) h1 k
        _ = Real.exp ((k : ℝ) * (c * r ^ 2 / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
        _ = Real.exp (c * r ^ 2) := by congr 1; field_simp
    have hpos_l : 0 < (c * r ^ 2 / (k : ℝ)) ^ k := by positivity
    rw [show -c * r ^ 2 = -(c * r ^ 2) by ring, Real.exp_neg]
    refine (inv_anti₀ hpos_l hpow).trans (le_of_eq ?_)
    rw [Real.rpow_neg hr.le, show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul, div_pow, mul_pow, div_pow]
    have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hc0 : c ≠ 0 := hc.ne'
    have hr0 : r ≠ 0 := hr.ne'
    field_simp
  have hmeas : AEStronglyMeasurable (fun w : ℂ => ‖w‖ ^ s * Real.exp (-c * ‖w‖ ^ 2)) volume :=
    ((continuous_norm.rpow_const fun _ => Or.inr hs).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable
  have hball : IntegrableOn (fun w : ℂ => ‖w‖ ^ s * Real.exp (-c * ‖w‖ ^ 2))
      (Metric.closedBall (0 : ℂ) 1) volume := by
    have hvol : volume (Metric.closedBall (0 : ℂ) 1) ≠ ∞ := by
      rw [volume_closedBall_complex]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
    refine (integrableOn_const (C := (1 : ℝ)) (hs := hvol)).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le)]
    have h1 : ‖w‖ ^ s ≤ 1 := Real.rpow_le_one (norm_nonneg _) hw hs
    have h2 : Real.exp (-c * ‖w‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖w‖])
    nlinarith [Real.rpow_nonneg (norm_nonneg w) s, Real.exp_pos (-c * ‖w‖ ^ 2)]
  have hout : IntegrableOn (fun w : ℂ => ‖w‖ ^ s * Real.exp (-c * ‖w‖ ^ 2))
      (Metric.closedBall (0 : ℂ) 1)ᶜ volume := by
    have hcompl : (Metric.closedBall (0 : ℂ) 1)ᶜ = {w : ℂ | (1 : ℝ) < ‖w‖} := by
      ext w; simp [Metric.mem_closedBall, dist_zero_right]
    rw [hcompl]
    refine ((integrableOn_norm_rpow_Ioi (s := -3) (by norm_num) one_pos).const_mul
      (((k : ℝ) / c) ^ k)).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_gt_norm 1)] with w hw
    have hw1 : (1 : ℝ) < ‖w‖ := hw
    have hw0 : 0 < ‖w‖ := zero_lt_one.trans hw1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le)]
    calc ‖w‖ ^ s * Real.exp (-c * ‖w‖ ^ 2)
        ≤ ‖w‖ ^ s * (((k : ℝ) / c) ^ k * ‖w‖ ^ (-(2 * (k : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hexp_bound ‖w‖ hw0) (Real.rpow_nonneg hw0.le _)
      _ = ((k : ℝ) / c) ^ k * ‖w‖ ^ (s - 2 * (k : ℝ)) := by
          rw [mul_left_comm, ← Real.rpow_add hw0, sub_eq_add_neg]
      _ ≤ ((k : ℝ) / c) ^ k * ‖w‖ ^ (-3 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hw1.le (by linarith)
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.closedBall (0 : ℂ) 1)]
  exact hball.union hout

private noncomputable def lehtoPhi (p δ : ℝ) (w : ℂ) : ℝ :=
  (‖w‖ ^ 2 + δ ^ 2) ^ (-1 / p) * Real.exp (-‖w‖ ^ 2)

private noncomputable def lehtoPsiDeriv (p δ : ℝ) (w : ℂ) : ℝ :=
  (-(1 / p) * (‖w‖ ^ 2 + δ ^ 2)⁻¹ - 1) * lehtoPhi p δ w

private noncomputable def lehtoTest (p δ : ℝ) (w : ℂ) : ℂ :=
  starRingEnd ℂ w * (lehtoPhi p δ w : ℂ)

private noncomputable def lehtoTestConj (p δ : ℝ) (w : ℂ) : ℂ :=
  w * (lehtoPhi p δ w : ℂ)

private lemma hasFDerivAt_sq_norm (w : ℂ) :
    HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2)
      ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM) w := by
  have heq : (fun z : ℂ => ‖z‖ ^ 2) = fun z => z.re ^ 2 + z.im ^ 2 := by
    ext z; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [heq]
  have h1 : HasFDerivAt (fun z : ℂ => z.re ^ 2) ((2 * w.re) • Complex.reCLM) w := by
    have h := (Complex.reCLM.hasFDerivAt (x := w)).mul (Complex.reCLM.hasFDerivAt (x := w))
    have hfun : (fun z : ℂ => z.re ^ 2) = fun z => Complex.reCLM z * Complex.reCLM z := by
      ext z; simp [sq]
    rw [hfun]
    refine h.congr_fderiv ?_
    ext v; simp; ring
  have h2 : HasFDerivAt (fun z : ℂ => z.im ^ 2) ((2 * w.im) • Complex.imCLM) w := by
    have h := (Complex.imCLM.hasFDerivAt (x := w)).mul (Complex.imCLM.hasFDerivAt (x := w))
    have hfun : (fun z : ℂ => z.im ^ 2) = fun z => Complex.imCLM z * Complex.imCLM z := by
      ext z; simp [sq]
    rw [hfun]
    refine h.congr_fderiv ?_
    ext v; simp; ring
  exact h1.add h2

private lemma hasFDerivAt_lehtoPhi {p δ : ℝ} (_hp : 1 < p) (hδ : 0 < δ) (w : ℂ) :
    HasFDerivAt (lehtoPhi p δ)
      (lehtoPsiDeriv p δ w • ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM)) w := by
  have hpos : 0 < ‖w‖ ^ 2 + δ ^ 2 := by positivity
  have hpsi : HasDerivAt (fun t : ℝ => (t + δ ^ 2) ^ (-1 / p) * Real.exp (-t))
      (lehtoPsiDeriv p δ w) (‖w‖ ^ 2) := by
    have h1 : HasDerivAt (fun t : ℝ => (t + δ ^ 2) ^ (-1 / p))
        ((-1 / p) * (‖w‖ ^ 2 + δ ^ 2) ^ (-1 / p - 1)) (‖w‖ ^ 2) :=
      (((hasDerivAt_id (‖w‖ ^ 2)).add_const (δ ^ 2)).rpow_const (p := -1 / p)
        (Or.inl hpos.ne')).congr_deriv (by simp only [id]; ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-‖w‖ ^ 2)) (‖w‖ ^ 2) :=
      ((hasDerivAt_id (‖w‖ ^ 2)).neg.exp).congr_deriv (by simp only [Pi.neg_apply, id]; ring)
    have hmul := h1.mul h2
    refine hmul.congr_deriv ?_
    have hexp : (‖w‖ ^ 2 + δ ^ 2) ^ (-1 / p - 1) =
        (‖w‖ ^ 2 + δ ^ 2) ^ (-1 / p) * (‖w‖ ^ 2 + δ ^ 2)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_neg_one]
    rw [lehtoPsiDeriv, lehtoPhi, hexp]; ring
  exact hpsi.comp_hasFDerivAt w (hasFDerivAt_sq_norm w)

private lemma lehtoTest_wirtinger {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ) :
    Differentiable ℝ (lehtoTest p δ) ∧
    (∀ w, wirtingerZ (lehtoTest p δ) w =
      (starRingEnd ℂ w) ^ 2 * (lehtoPsiDeriv p δ w : ℂ)) ∧
    (∀ w, wirtingerZBar (lehtoTest p δ) w =
      (lehtoPhi p δ w : ℂ) + ((‖w‖ ^ 2 : ℝ) : ℂ) * (lehtoPsiDeriv p δ w : ℂ)) ∧
    (∀ w, ‖fderiv ℝ (lehtoTest p δ) w‖ ≤
      |lehtoPhi p δ w| + 2 * ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w|) := by
  have hfd : ∀ w : ℂ, HasFDerivAt (lehtoTest p δ)
      ((lehtoPhi p δ w : ℂ) • Complex.conjCLE.toContinuousLinearMap +
        starRingEnd ℂ w • (Complex.ofRealCLM.comp
          (lehtoPsiDeriv p δ w •
            ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM)))) w := by
    intro w
    have h1 : HasFDerivAt (fun z : ℂ => starRingEnd ℂ z)
        Complex.conjCLE.toContinuousLinearMap w := Complex.conjCLE.hasFDerivAt
    have h2 : HasFDerivAt (fun z : ℂ => (lehtoPhi p δ z : ℂ))
        (Complex.ofRealCLM.comp (lehtoPsiDeriv p δ w •
          ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM))) w :=
      Complex.ofRealCLM.hasFDerivAt.comp w (hasFDerivAt_lehtoPhi hp hδ w)
    have hm := h1.mul h2
    refine hm.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
    ring
  refine ⟨fun w => (hfd w).differentiableAt, fun w => ?_, fun w => ?_, fun w => ?_⟩
  · rw [wirtingerZ, (hfd w).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.ofRealCLM_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, map_one, Complex.conj_I,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul]
    have hconj : starRingEnd ℂ w = (w.re : ℂ) - Complex.I * (w.im : ℂ) := by
      apply Complex.ext <;> simp
    push_cast; rw [hconj]; ring_nf; rw [Complex.I_sq]; ring
  · rw [wirtingerZBar, (hfd w).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.ofRealCLM_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, map_one, Complex.conj_I,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul]
    have hconj : starRingEnd ℂ w * ((w.re : ℂ) + Complex.I * (w.im : ℂ)) =
        ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      have hw : (w.re : ℂ) + Complex.I * (w.im : ℂ) = w := by apply Complex.ext <;> simp
      rw [hw, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    rw [← hconj]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  · rw [(hfd w).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.ofRealCLM_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    have hinner : 2 * w.re * v.re + 2 * w.im * v.im = 2 * inner ℝ w v := by
      rw [Complex.inner]; simp; ring
    have hcs : |2 * w.re * v.re + 2 * w.im * v.im| ≤ 2 * ‖w‖ * ‖v‖ := by
      rw [hinner, abs_mul, abs_of_pos two_pos]
      have h := abs_real_inner_le_norm w v
      linarith
    calc ‖(lehtoPhi p δ w : ℂ) * starRingEnd ℂ v +
          starRingEnd ℂ w * ((lehtoPsiDeriv p δ w * (2 * w.re * v.re + 2 * w.im * v.im) : ℝ) : ℂ)‖
        ≤ ‖(lehtoPhi p δ w : ℂ) * starRingEnd ℂ v‖ +
            ‖starRingEnd ℂ w *
              ((lehtoPsiDeriv p δ w * (2 * w.re * v.re + 2 * w.im * v.im) : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ = |lehtoPhi p δ w| * ‖v‖ +
            ‖w‖ * (|lehtoPsiDeriv p δ w| * |2 * w.re * v.re + 2 * w.im * v.im|) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, RCLike.norm_conj,
            RCLike.norm_conj, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      _ ≤ |lehtoPhi p δ w| * ‖v‖ + ‖w‖ * (|lehtoPsiDeriv p δ w| * (2 * ‖w‖ * ‖v‖)) := by
          gcongr
      _ = (|lehtoPhi p δ w| + 2 * ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w|) * ‖v‖ := by ring

private lemma lehtoTestConj_wirtinger {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ) :
    Differentiable ℝ (lehtoTestConj p δ) ∧
    (∀ w, wirtingerZ (lehtoTestConj p δ) w =
      (lehtoPhi p δ w : ℂ) + ((‖w‖ ^ 2 : ℝ) : ℂ) * (lehtoPsiDeriv p δ w : ℂ)) ∧
    (∀ w, wirtingerZBar (lehtoTestConj p δ) w =
      w ^ 2 * (lehtoPsiDeriv p δ w : ℂ)) ∧
    (∀ w, ‖fderiv ℝ (lehtoTestConj p δ) w‖ ≤
      |lehtoPhi p δ w| + 2 * ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w|) := by
  have hfd : ∀ w : ℂ, HasFDerivAt (lehtoTestConj p δ)
      ((lehtoPhi p δ w : ℂ) • ContinuousLinearMap.id ℝ ℂ +
        w • (Complex.ofRealCLM.comp
          (lehtoPsiDeriv p δ w •
            ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM)))) w := by
    intro w
    have h1 : HasFDerivAt (fun z : ℂ => z) (ContinuousLinearMap.id ℝ ℂ) w := hasFDerivAt_id w
    have h2 : HasFDerivAt (fun z : ℂ => (lehtoPhi p δ z : ℂ))
        (Complex.ofRealCLM.comp (lehtoPsiDeriv p δ w •
          ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM))) w :=
      Complex.ofRealCLM.hasFDerivAt.comp w (hasFDerivAt_lehtoPhi hp hδ w)
    have hm := h1.mul h2
    refine hm.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    ring
  refine ⟨fun w => (hfd w).differentiableAt, fun w => ?_, fun w => ?_, fun w => ?_⟩
  · rw [wirtingerZ, (hfd w).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      smul_eq_mul]
    have hconj : w * ((w.re : ℂ) - Complex.I * (w.im : ℂ)) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      have hwc : (w.re : ℂ) - Complex.I * (w.im : ℂ) = starRingEnd ℂ w := by
        apply Complex.ext <;> simp
      rw [hwc, Complex.mul_conj', Complex.ofReal_pow]
    rw [← hconj]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  · rw [wirtingerZBar, (hfd w).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      smul_eq_mul]
    have hw : w ^ 2 = w * ((w.re : ℂ) + Complex.I * (w.im : ℂ)) := by
      have h : (w.re : ℂ) + Complex.I * (w.im : ℂ) = w := by apply Complex.ext <;> simp
      rw [h, sq]
    rw [hw]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  · rw [(hfd w).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, smul_eq_mul]
    have hinner : 2 * w.re * v.re + 2 * w.im * v.im = 2 * inner ℝ w v := by
      rw [Complex.inner]; simp; ring
    have hcs : |2 * w.re * v.re + 2 * w.im * v.im| ≤ 2 * ‖w‖ * ‖v‖ := by
      rw [hinner, abs_mul, abs_of_pos two_pos]
      linarith [abs_real_inner_le_norm w v]
    calc ‖(lehtoPhi p δ w : ℂ) * v +
          w * ((lehtoPsiDeriv p δ w * (2 * w.re * v.re + 2 * w.im * v.im) : ℝ) : ℂ)‖
        ≤ ‖(lehtoPhi p δ w : ℂ) * v‖ +
            ‖w * ((lehtoPsiDeriv p δ w * (2 * w.re * v.re + 2 * w.im * v.im) : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ = |lehtoPhi p δ w| * ‖v‖ +
            ‖w‖ * (|lehtoPsiDeriv p δ w| * |2 * w.re * v.re + 2 * w.im * v.im|) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      _ ≤ |lehtoPhi p δ w| * ‖v‖ + ‖w‖ * (|lehtoPsiDeriv p δ w| * (2 * ‖w‖ * ‖v‖)) := by gcongr
      _ = (|lehtoPhi p δ w| + 2 * ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w|) * ‖v‖ := by ring

private lemma lehto_regularity {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ) :
    Integrable (lehtoTest p δ) volume ∧ Integrable (fderiv ℝ (lehtoTest p δ)) volume ∧
    MemLp (wirtingerZ (lehtoTest p δ)) 2 volume ∧
    MemLp (wirtingerZBar (lehtoTest p δ)) 2 volume ∧
    Integrable (lehtoTestConj p δ) volume ∧ Integrable (fderiv ℝ (lehtoTestConj p δ)) volume ∧
    MemLp (wirtingerZ (lehtoTestConj p δ)) 2 volume ∧
    MemLp (wirtingerZBar (lehtoTestConj p δ)) 2 volume := by
  have hp0 : 0 < p := by linarith
  have hphi_le : ∀ w : ℂ, |lehtoPhi p δ w| ≤ (δ ^ 2) ^ (-1 / p) * Real.exp (-‖w‖ ^ 2) := by
    intro w
    have hnn : 0 ≤ lehtoPhi p δ w :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
    rw [abs_of_nonneg hnn, lehtoPhi]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [sq_nonneg ‖w‖]) (by
      rw [neg_div]; linarith [div_pos one_pos hp0])
  have hpsi_le : ∀ w : ℂ, |lehtoPsiDeriv p δ w| ≤
      (1 / p * (δ ^ 2)⁻¹ + 1) * (δ ^ 2) ^ (-1 / p) * Real.exp (-‖w‖ ^ 2) := by
    intro w
    rw [lehtoPsiDeriv, abs_mul]
    have h1 : |-(1 / p) * (‖w‖ ^ 2 + δ ^ 2)⁻¹ - 1| ≤ 1 / p * (δ ^ 2)⁻¹ + 1 := by
      have hneg : -(1 / p) * (‖w‖ ^ 2 + δ ^ 2)⁻¹ - 1 ≤ 0 := by
        have : 0 ≤ 1 / p * (‖w‖ ^ 2 + δ ^ 2)⁻¹ := by positivity
        linarith
      rw [abs_of_nonpos hneg]
      have hinv : (‖w‖ ^ 2 + δ ^ 2)⁻¹ ≤ (δ ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith [sq_nonneg ‖w‖])
      nlinarith [div_pos one_pos hp0]
    calc |-(1 / p) * (‖w‖ ^ 2 + δ ^ 2)⁻¹ - 1| * |lehtoPhi p δ w|
        ≤ (1 / p * (δ ^ 2)⁻¹ + 1) * ((δ ^ 2) ^ (-1 / p) * Real.exp (-‖w‖ ^ 2)) :=
          mul_le_mul h1 (hphi_le w) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  set C₀ : ℝ := (δ ^ 2) ^ (-1 / p)
  set C₁ : ℝ := (1 / p * (δ ^ 2)⁻¹ + 1) * C₀
  have hI0 : Integrable (fun w : ℂ => Real.exp (-‖w‖ ^ 2)) volume := by
    simpa using integrable_norm_rpow_mul_exp_neg_sq (s := 0) le_rfl one_pos
  have hI1 : Integrable (fun w : ℂ => ‖w‖ * Real.exp (-‖w‖ ^ 2)) volume := by
    simpa using integrable_norm_rpow_mul_exp_neg_sq (s := 1) zero_le_one one_pos
  have hI2 : Integrable (fun w : ℂ => ‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) volume := by
    simpa [Real.rpow_two] using integrable_norm_rpow_mul_exp_neg_sq (s := 2) (by norm_num) one_pos
  have hI0_2 : Integrable (fun w : ℂ => Real.exp (-2 * ‖w‖ ^ 2)) volume := by
    simpa using integrable_norm_rpow_mul_exp_neg_sq (s := 0) le_rfl two_pos
  have hI4_2 : Integrable (fun w : ℂ => ‖w‖ ^ 4 * Real.exp (-2 * ‖w‖ ^ 2)) volume := by
    refine (integrable_norm_rpow_mul_exp_neg_sq (s := (4 : ℝ)) (by norm_num) two_pos).congr
      (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hcont_phi : Continuous (lehtoPhi p δ) :=
    ((continuous_norm.pow 2 |>.add continuous_const).rpow_const fun w =>
      Or.inl (show ‖w‖ ^ 2 + δ ^ 2 ≠ 0 by positivity)).mul
      (Real.continuous_exp.comp (continuous_norm.pow 2).neg)
  have hcont_psi : Continuous (lehtoPsiDeriv p δ) :=
    ((continuous_const.mul ((continuous_norm.pow 2 |>.add continuous_const).inv₀ fun w =>
      show ‖w‖ ^ 2 + δ ^ 2 ≠ 0 by positivity)).sub continuous_const).mul hcont_phi
  obtain ⟨hd1, hz1, hzb1, hfd1⟩ := lehtoTest_wirtinger hp hδ
  obtain ⟨hd2, hz2, hzb2, hfd2⟩ := lehtoTestConj_wirtinger hp hδ
  have hdom_fd : Integrable (fun w : ℂ =>
      C₀ * Real.exp (-‖w‖ ^ 2) + 2 * C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2))) volume :=
    (hI0.const_mul C₀).add (hI2.const_mul (2 * C₁))
  have hfd_bound : ∀ w, |lehtoPhi p δ w| + 2 * ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w| ≤
      C₀ * Real.exp (-‖w‖ ^ 2) + 2 * C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) := fun w =>
    add_le_add (hphi_le w) (by
      calc 2 * ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w|
          ≤ 2 * ‖w‖ ^ 2 * (C₁ * Real.exp (-‖w‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hpsi_le w) (by positivity)
        _ = 2 * C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) := by ring)
  have hmem2_from_bound : ∀ {u : ℂ → ℂ}, Continuous u →
      (∀ w, ‖u w‖ ≤ C₀ * Real.exp (-‖w‖ ^ 2) + C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2))) →
      MemLp u 2 volume := by
    intro u hu hub
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hu.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hsq_int : Integrable (fun w : ℂ =>
        2 * C₀ ^ 2 * Real.exp (-2 * ‖w‖ ^ 2) +
          2 * C₁ ^ 2 * (‖w‖ ^ 4 * Real.exp (-2 * ‖w‖ ^ 2))) volume :=
      (hI0_2.const_mul (2 * C₀ ^ 2)).add (hI4_2.const_mul (2 * C₁ ^ 2))
    have hle : ∀ w, ‖u w‖ ^ 2 ≤
        2 * C₀ ^ 2 * Real.exp (-2 * ‖w‖ ^ 2) +
          2 * C₁ ^ 2 * (‖w‖ ^ 4 * Real.exp (-2 * ‖w‖ ^ 2)) := by
      intro w
      have h1 := hub w
      have hsq : ‖u w‖ ^ 2 ≤
          2 * (C₀ * Real.exp (-‖w‖ ^ 2)) ^ 2 +
            2 * (C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2))) ^ 2 := by
        nlinarith [sq_nonneg (C₀ * Real.exp (-‖w‖ ^ 2) - C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2))),
          norm_nonneg (u w)]
      have hexp2 : (Real.exp (-‖w‖ ^ 2)) ^ 2 = Real.exp (-2 * ‖w‖ ^ 2) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      calc ‖u w‖ ^ 2 ≤ 2 * (C₀ * Real.exp (-‖w‖ ^ 2)) ^ 2 +
            2 * (C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2))) ^ 2 := hsq
        _ = 2 * C₀ ^ 2 * (Real.exp (-‖w‖ ^ 2)) ^ 2 +
            2 * C₁ ^ 2 * (‖w‖ ^ 4 * (Real.exp (-‖w‖ ^ 2)) ^ 2) := by ring
        _ = 2 * C₀ ^ 2 * Real.exp (-2 * ‖w‖ ^ 2) +
            2 * C₁ ^ 2 * (‖w‖ ^ 4 * Real.exp (-2 * ‖w‖ ^ 2)) := by rw [hexp2]
    have hfin : ∫⁻ w : ℂ, ‖u w‖ₑ ^ 2 ≤ ∫⁻ w : ℂ, ENNReal.ofReal
        (2 * C₀ ^ 2 * Real.exp (-2 * ‖w‖ ^ 2) +
          2 * C₁ ^ 2 * (‖w‖ ^ 4 * Real.exp (-2 * ‖w‖ ^ 2))) := by
      refine lintegral_mono fun w => ?_
      rw [eNorm_eq_ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
      exact ENNReal.ofReal_le_ofReal (hle w)
    refine ne_top_of_le_ne_top ?_ hfin
    rw [← ofReal_integral_eq_lintegral_ofReal hsq_int
      (Eventually.of_forall fun w => by positivity)]
    exact ENNReal.ofReal_ne_top
  have hcont_test : Continuous (lehtoTest p δ) :=
    Complex.continuous_conj.mul (Complex.continuous_ofReal.comp hcont_phi)
  have hcont_testC : Continuous (lehtoTestConj p δ) :=
    continuous_id.mul (Complex.continuous_ofReal.comp hcont_phi)
  have hcont_dz1 : Continuous (wirtingerZ (lehtoTest p δ)) := by
    have heq : wirtingerZ (lehtoTest p δ) =
        fun w => (starRingEnd ℂ w) ^ 2 * (lehtoPsiDeriv p δ w : ℂ) := funext hz1
    rw [heq]; exact (Complex.continuous_conj.pow 2).mul (Complex.continuous_ofReal.comp hcont_psi)
  have hcont_dzb1 : Continuous (wirtingerZBar (lehtoTest p δ)) := by
    have heq : wirtingerZBar (lehtoTest p δ) =
        fun w => (lehtoPhi p δ w : ℂ) + ((‖w‖ ^ 2 : ℝ) : ℂ) * (lehtoPsiDeriv p δ w : ℂ) :=
      funext hzb1
    rw [heq]
    exact (Complex.continuous_ofReal.comp hcont_phi).add
      ((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).mul
        (Complex.continuous_ofReal.comp hcont_psi))
  have hcont_dz2 : Continuous (wirtingerZ (lehtoTestConj p δ)) := by
    have heq : wirtingerZ (lehtoTestConj p δ) = wirtingerZBar (lehtoTest p δ) := by
      ext w; rw [hz2, hzb1]
    rw [heq]; exact hcont_dzb1
  have hcont_dzb2 : Continuous (wirtingerZBar (lehtoTestConj p δ)) := by
    have heq : wirtingerZBar (lehtoTestConj p δ) =
        fun w => w ^ 2 * (lehtoPsiDeriv p δ w : ℂ) := funext hzb2
    rw [heq]; exact (continuous_id.pow 2).mul (Complex.continuous_ofReal.comp hcont_psi)
  have hfd_meas1 : AEStronglyMeasurable (fderiv ℝ (lehtoTest p δ)) volume :=
    (measurable_fderiv ℝ (lehtoTest p δ)).aestronglyMeasurable
  have hfd_meas2 : AEStronglyMeasurable (fderiv ℝ (lehtoTestConj p δ)) volume :=
    (measurable_fderiv ℝ (lehtoTestConj p δ)).aestronglyMeasurable
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (hI1.const_mul C₀).mono' hcont_test.aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [lehtoTest, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    calc ‖w‖ * |lehtoPhi p δ w| ≤ ‖w‖ * (C₀ * Real.exp (-‖w‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hphi_le w) (norm_nonneg _)
      _ = C₀ * (‖w‖ * Real.exp (-‖w‖ ^ 2)) := by ring
  · exact hdom_fd.mono' hfd_meas1 (Eventually.of_forall fun w => (hfd1 w).trans (hfd_bound w))
  · refine hmem2_from_bound hcont_dz1 fun w => ?_
    rw [hz1, norm_mul, norm_pow, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w| ≤ C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) := by
      calc ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w| ≤ ‖w‖ ^ 2 * (C₁ * Real.exp (-‖w‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hpsi_le w) (sq_nonneg _)
        _ = C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) := by ring
    linarith [mul_nonneg (Real.rpow_nonneg (sq_nonneg δ) (-1 / p)) (Real.exp_pos (-‖w‖ ^ 2)).le]
  · refine hmem2_from_bound hcont_dzb1 fun w => ?_
    rw [hzb1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact hphi_le w
    · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_eq_abs]
      calc ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w| ≤ ‖w‖ ^ 2 * (C₁ * Real.exp (-‖w‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hpsi_le w) (sq_nonneg _)
        _ = C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) := by ring
  · refine (hI1.const_mul C₀).mono' hcont_testC.aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [lehtoTestConj, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖w‖ * |lehtoPhi p δ w| ≤ ‖w‖ * (C₀ * Real.exp (-‖w‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hphi_le w) (norm_nonneg _)
      _ = C₀ * (‖w‖ * Real.exp (-‖w‖ ^ 2)) := by ring
  · exact hdom_fd.mono' hfd_meas2 (Eventually.of_forall fun w => (hfd2 w).trans (hfd_bound w))
  · refine hmem2_from_bound hcont_dz2 fun w => ?_
    rw [hz2]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact hphi_le w
    · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_eq_abs]
      calc ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w| ≤ ‖w‖ ^ 2 * (C₁ * Real.exp (-‖w‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hpsi_le w) (sq_nonneg _)
        _ = C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) := by ring
  · refine hmem2_from_bound hcont_dzb2 fun w => ?_
    rw [hzb2, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w| ≤ C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) := by
      calc ‖w‖ ^ 2 * |lehtoPsiDeriv p δ w| ≤ ‖w‖ ^ 2 * (C₁ * Real.exp (-‖w‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hpsi_le w) (sq_nonneg _)
        _ = C₁ * (‖w‖ ^ 2 * Real.exp (-‖w‖ ^ 2)) := by ring
    linarith [mul_nonneg (Real.rpow_nonneg (sq_nonneg δ) (-1 / p)) (Real.exp_pos (-‖w‖ ^ 2)).le]

private lemma lehto_E1_bound {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ) :
    ∫⁻ w : ℂ, ‖δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ * lehtoPhi p δ w‖ₑ ^ p ≤
      ENNReal.ofReal (Real.pi / p) := by
  have hp0 : 0 < p := by linarith
  have hpt : ∀ w : ℂ, ‖δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ * lehtoPhi p δ w‖ₑ ^ p ≤
      ENNReal.ofReal (δ ^ (2 * p) * (‖w‖ ^ 2 + δ ^ 2) ^ (-p - 1)) := by
    intro w
    have hpos : 0 < ‖w‖ ^ 2 + δ ^ 2 := by positivity
    have hnn : 0 ≤ δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ * lehtoPhi p δ w := by
      unfold lehtoPhi; positivity
    rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn hp0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [lehtoPhi, ← mul_assoc, Real.mul_rpow (by positivity) (Real.exp_pos _).le]
    have hexp_le : (Real.exp (-‖w‖ ^ 2)) ^ p ≤ 1 :=
      Real.rpow_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖w‖]))
        hp0.le
    calc (δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ * (‖w‖ ^ 2 + δ ^ 2) ^ (-1 / p)) ^ p *
          (Real.exp (-‖w‖ ^ 2)) ^ p
        ≤ (δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ * (‖w‖ ^ 2 + δ ^ 2) ^ (-1 / p)) ^ p * 1 :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = δ ^ (2 * p) * (‖w‖ ^ 2 + δ ^ 2) ^ (-p - 1) := by
          rw [mul_one, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_neg_one (‖w‖ ^ 2 + δ ^ 2), ← Real.rpow_mul hpos.le,
            ← Real.rpow_mul hpos.le, mul_assoc, ← Real.rpow_add hpos]
          congr 1
          · rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le]
            congr 1
          · congr 1; have hp_ne : p ≠ 0 := hp0.ne'; field_simp; ring
  have hrad_int : ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal r * ENNReal.ofReal (δ ^ (2 * p) * (r ^ 2 + δ ^ 2) ^ (-p - 1)) =
      ENNReal.ofReal (1 / (2 * p)) := by
    have hcongr : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal r * ENNReal.ofReal (δ ^ (2 * p) * (r ^ 2 + δ ^ 2) ^ (-p - 1)) =
          ENNReal.ofReal (δ ^ (2 * p) * (r * (r ^ 2 + δ ^ 2) ^ (-p - 1))) := fun r hr => by
      rw [← ENNReal.ofReal_mul (le_of_lt hr)]; congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
    have hint : IntegrableOn (fun r : ℝ => r * (r ^ 2 + δ ^ 2) ^ (-p - 1)) (Ioi 0) volume := by
      have hmeas : AEStronglyMeasurable (fun r : ℝ => r * (r ^ 2 + δ ^ 2) ^ (-p - 1))
          (volume.restrict (Ioi 0)) :=
        (continuous_id.mul (((continuous_pow 2).add continuous_const).rpow_const fun r =>
          Or.inl (show r ^ 2 + δ ^ 2 ≠ 0 by positivity))).aestronglyMeasurable
      have h1 : IntegrableOn (fun r : ℝ => r * (r ^ 2 + δ ^ 2) ^ (-p - 1)) (Ioc 0 1) volume :=
        (continuous_id.mul (((continuous_pow 2).add continuous_const).rpow_const fun r =>
          Or.inl (show r ^ 2 + δ ^ 2 ≠ 0 by positivity))).continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      have h2 : IntegrableOn (fun r : ℝ => r * (r ^ 2 + δ ^ 2) ^ (-p - 1)) (Ioi 1) volume := by
        refine (integrableOn_Ioi_rpow_of_lt (a := -2 * p - 1) (by linarith) one_pos).mono'
          (hmeas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr1 : (1 : ℝ) < r := hr
        have hr0 : 0 < r := zero_lt_one.trans hr1
        rw [Real.norm_of_nonneg (mul_nonneg hr0.le (Real.rpow_nonneg (by positivity) _))]
        have h1 : (r ^ 2 + δ ^ 2) ^ (-p - 1) ≤ (r ^ 2) ^ (-p - 1) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos hr0 2) (by linarith [sq_nonneg δ]) (by linarith)
        calc r * (r ^ 2 + δ ^ 2) ^ (-p - 1) ≤ r * (r ^ 2) ^ (-p - 1) :=
              mul_le_mul_of_nonneg_left h1 hr0.le
          _ = r ^ (-2 * p - 1) := by
              rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]
              conv_lhs => arg 1; rw [← Real.rpow_one r]
              rw [← Real.rpow_add hr0]
              congr 1; push_cast; ring
      exact (Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)) ▸ h1.union h2
    have hF : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ => -((t ^ 2 + δ ^ 2) ^ (-p)) / (2 * p))
        (r * (r ^ 2 + δ ^ 2) ^ (-p - 1)) r := by
      intro r _
      have hpos : 0 < r ^ 2 + δ ^ 2 := by positivity
      have ha : HasDerivAt (fun t : ℝ => t ^ 2 + δ ^ 2) (2 * r) r := by
        simpa [pow_one] using (hasDerivAt_pow 2 r).add_const (δ ^ 2)
      have hb := (Real.hasDerivAt_rpow_const (p := -p) (Or.inl hpos.ne')).comp r ha
      have hc := (hb.neg).div_const (2 * p)
      refine hc.congr_deriv ?_
      have hp_ne : p ≠ 0 := hp0.ne'
      field_simp
    have hF_lim : Tendsto (fun t : ℝ => -((t ^ 2 + δ ^ 2) ^ (-p)) / (2 * p)) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun t : ℝ => t ^ 2 + δ ^ 2) atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds)
      have ht2 : Tendsto (fun t : ℝ => (t ^ 2 + δ ^ 2) ^ (-p)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hp0).comp ht1
      simpa using (ht2.neg).div_const (2 * p)
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hF hint hF_lim
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul (δ ^ (2 * p))) ?_]
    · rw [integral_const_mul, hval]
      congr 1
      rw [zero_pow two_ne_zero, zero_add, zero_sub, neg_div, neg_neg,
        ← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le, mul_div_assoc',
        ← Real.rpow_add hδ]
      have hexp : 2 * p + ((2 : ℕ) : ℝ) * -p = 0 := by push_cast; ring
      rw [hexp, Real.rpow_zero]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (by positivity)
        (mul_nonneg (le_of_lt hr) (Real.rpow_nonneg (by positivity) _))
  have hmeas_rad : Measurable (fun r : ℝ =>
      ENNReal.ofReal (δ ^ (2 * p) * (r ^ 2 + δ ^ 2) ^ (-p - 1))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul (((measurable_id.pow_const 2).add measurable_const).pow_const _))
  calc ∫⁻ w : ℂ, ‖δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ * lehtoPhi p δ w‖ₑ ^ p
      ≤ ∫⁻ w : ℂ, ENNReal.ofReal (δ ^ (2 * p) * (‖w‖ ^ 2 + δ ^ 2) ^ (-p - 1)) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
            ENNReal.ofReal (δ ^ (2 * p) * (r ^ 2 + δ ^ 2) ^ (-p - 1)) :=
        lintegral_radial hmeas_rad
    _ = ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (1 / (2 * p)) := by rw [hrad_int]
    _ = ENNReal.ofReal (Real.pi / p) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp

/-- Sharp lower bound `p* - 1 ≤ C` for any admissible `L^p` bound constant `C` (`p > 1`). -/
public theorem pstar_sub_one_le_of_isBound {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C)
    (hB : IsBound p C) : pstar p - 1 ≤ C := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hΦ_cont : ∀ δ : ℝ, 0 < δ → Continuous (lehtoPhi p δ) := fun δ hδ =>
    ((continuous_norm.pow 2 |>.add continuous_const).rpow_const fun w =>
      Or.inl (show ‖w‖ ^ 2 + δ ^ 2 ≠ 0 by positivity)).mul
      (Real.continuous_exp.comp (continuous_norm.pow 2).neg)
  have hI_E2 : Integrable (fun w : ℂ => ‖w‖ ^ (2 * p - 2) * Real.exp (-p * ‖w‖ ^ 2)) volume :=
    integrable_norm_rpow_mul_exp_neg_sq (by linarith) hp0
  set C₂ : ℝ := (∫ w : ℂ, ‖w‖ ^ (2 * p - 2) * Real.exp (-p * ‖w‖ ^ 2)) ^ (1 / p)
  have hC₂_nonneg : 0 ≤ C₂ := Real.rpow_nonneg
    (integral_nonneg fun w => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le) _
  set C₁ : ℝ := (Real.pi / p) ^ (1 / p)
  have hC₁_nonneg : 0 ≤ C₁ := Real.rpow_nonneg (by positivity) _
  have hE1_eLp : ∀ δ : ℝ, 0 < δ →
      eLpNorm (fun w : ℂ => δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ * lehtoPhi p δ w)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C₁ := by
    intro δ hδ
    have hmeas : AEStronglyMeasurable
        (fun w : ℂ => δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ * lehtoPhi p δ w) volume :=
      ((continuous_const.mul ((continuous_norm.pow 2 |>.add continuous_const).inv₀ fun w =>
        show ‖w‖ ^ 2 + δ ^ 2 ≠ 0 by positivity)).mul (hΦ_cont δ hδ)).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hp0.le]
    calc (∫⁻ w : ℂ, ‖δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ * lehtoPhi p δ w‖ₑ ^ p) ^ (1 / p)
        ≤ ENNReal.ofReal (Real.pi / p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (lehto_E1_bound hp hδ) (by positivity)
      _ = ENNReal.ofReal C₁ := ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
  have hE2_eLp : ∀ δ : ℝ, 0 < δ →
      eLpNorm (fun w : ℂ => ‖w‖ ^ 2 * lehtoPhi p δ w) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C₂ := by
    intro δ hδ
    have hmeas : AEStronglyMeasurable (fun w : ℂ => ‖w‖ ^ 2 * lehtoPhi p δ w) volume :=
      ((continuous_norm.pow 2).mul (hΦ_cont δ hδ)).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hp0.le]
    have hpt : ∀ w : ℂ, ‖‖w‖ ^ 2 * lehtoPhi p δ w‖ₑ ^ p ≤
        ENNReal.ofReal (‖w‖ ^ (2 * p - 2) * Real.exp (-p * ‖w‖ ^ 2)) := by
      intro w
      have hnn : 0 ≤ ‖w‖ ^ 2 * lehtoPhi p δ w := by unfold lehtoPhi; positivity
      rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn hp0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hw0 : ‖w‖ = 0
      · simp [lehtoPhi, hw0, Real.zero_rpow (by linarith : 2 * p - 2 ≠ 0),
          Real.zero_rpow hp0.ne']
      · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
        rw [lehtoPhi, ← mul_assoc, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
          Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.exp_mul]
        have hexp_eq : -‖w‖ ^ 2 * p = -p * ‖w‖ ^ 2 := by ring
        rw [hexp_eq]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h1 : (‖w‖ ^ 2 + δ ^ 2) ^ (-1 / p) ≤ (‖w‖ ^ 2) ^ (-1 / p) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos hw_pos 2) (by linarith [sq_nonneg δ])
            (by rw [neg_div]; linarith [div_pos one_pos hp0])
        calc (‖w‖ ^ 2) ^ p * ((‖w‖ ^ 2 + δ ^ 2) ^ (-1 / p)) ^ p
            ≤ (‖w‖ ^ 2) ^ p * ((‖w‖ ^ 2) ^ (-1 / p)) ^ p :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) h1 hp0.le) (by positivity)
          _ = ‖w‖ ^ (2 * p - 2) := by
              rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul hw_pos.le, ← Real.rpow_mul hw_pos.le,
                ← Real.rpow_mul hw_pos.le, ← Real.rpow_add hw_pos]
              congr 1; push_cast; have hp_ne : p ≠ 0 := hp0.ne'; field_simp; ring
    have hint_le : ∫⁻ w : ℂ, ‖‖w‖ ^ 2 * lehtoPhi p δ w‖ₑ ^ p ≤
        ENNReal.ofReal (∫ w : ℂ, ‖w‖ ^ (2 * p - 2) * Real.exp (-p * ‖w‖ ^ 2)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hI_E2
        (Eventually.of_forall fun w => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.exp_pos _).le)]
      exact lintegral_mono hpt
    calc (∫⁻ w : ℂ, ‖‖w‖ ^ 2 * lehtoPhi p δ w‖ₑ ^ p) ^ (1 / p)
        ≤ ENNReal.ofReal (∫ w : ℂ, ‖w‖ ^ (2 * p - 2) * Real.exp (-p * ‖w‖ ^ 2)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hint_le (by positivity)
      _ = ENNReal.ofReal C₂ := ENNReal.ofReal_rpow_of_nonneg
          (integral_nonneg fun w => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.exp_pos _).le) (by positivity)
  have hM_fin : ∀ δ : ℝ, 0 < δ → eLpNorm (lehtoPhi p δ) (ENNReal.ofReal p) volume ≠ ∞ := by
    intro δ hδ
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top (hΦ_cont δ hδ).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    have hI0 : Integrable (fun w : ℂ => Real.exp (-p * ‖w‖ ^ 2)) volume := by
      simpa using integrable_norm_rpow_mul_exp_neg_sq (s := 0) le_rfl hp0
    have hle : ∫⁻ w : ℂ, ‖lehtoPhi p δ w‖ₑ ^ p ≤
        ENNReal.ofReal (δ ^ (-2 : ℝ)) *
          ENNReal.ofReal (∫ w : ℂ, Real.exp (-p * ‖w‖ ^ 2)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hI0
        (Eventually.of_forall fun w => (Real.exp_pos _).le),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun w => ?_
      have hnn : 0 ≤ lehtoPhi p δ w := by unfold lehtoPhi; positivity
      rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn hp0.le,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [lehtoPhi, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
        show -‖w‖ ^ 2 * p = -p * ‖w‖ ^ 2 by ring]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [← Real.rpow_mul (by positivity), show -1 / p * p = -1 by field_simp, Real.rpow_neg_one,
        Real.rpow_neg hδ.le, Real.rpow_two]
      exact inv_anti₀ (pow_pos hδ 2) (by linarith [sq_nonneg ‖w‖])
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hle
  have hM_blowup : ∀ K : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ENNReal.ofReal K ≤ eLpNorm (lehtoPhi p δ) (ENNReal.ofReal p) volume := by
    intro K
    set δ : ℝ := min (1 / 2) (Real.exp (-(max K 1 ^ p / (Real.pi * Real.exp (-p)))))
    have hδ : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
    have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨δ, hδ, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top (hΦ_cont δ hδ).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    have hlog_ge : max K 1 ^ p ≤ Real.pi * Real.exp (-p) * Real.log (1 / δ) := by
      have hle_exp : δ ≤ Real.exp (-(max K 1 ^ p / (Real.pi * Real.exp (-p)))) := min_le_right _ _
      have hlog := Real.log_le_log hδ hle_exp
      rw [Real.log_exp] at hlog
      rw [one_div, Real.log_inv]
      have hpos_den : 0 < Real.pi * Real.exp (-p) := by positivity
      have h1 : max K 1 ^ p / (Real.pi * Real.exp (-p)) ≤ -Real.log δ := by linarith
      rwa [div_le_iff₀ hpos_den, mul_comm] at h1
    have hann_le : ENNReal.ofReal (Real.pi * Real.exp (-p) * Real.log (1 / δ)) ≤
        ∫⁻ w : ℂ, ‖lehtoPhi p δ w‖ₑ ^ p := by
      have hsub : ∫⁻ w in {w : ℂ | δ < ‖w‖ ∧ ‖w‖ < 1},
            ENNReal.ofReal (Real.exp (-p) / 2 * ‖w‖ ^ (-2 : ℝ)) ≤
          ∫⁻ w : ℂ, ‖lehtoPhi p δ w‖ₑ ^ p := by
        refine (setLIntegral_mono' (measurableSet_annulus δ 1) fun w hw => ?_).trans
          (setLIntegral_le_lintegral _ _)
        have hw0 : 0 < ‖w‖ := hδ.trans hw.1
        have hnn : 0 ≤ lehtoPhi p δ w := by unfold lehtoPhi; positivity
        rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn hp0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [lehtoPhi, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
          ← Real.rpow_mul (by positivity), show -1 / p * p = -1 by field_simp, Real.rpow_neg_one,
          ← Real.exp_mul, show -‖w‖ ^ 2 * p = -p * ‖w‖ ^ 2 by ring,
          Real.rpow_neg hw0.le, Real.rpow_two]
        have h1 : (2 * ‖w‖ ^ 2)⁻¹ ≤ (‖w‖ ^ 2 + δ ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (by nlinarith [hw.1])
        have h2 : Real.exp (-p) ≤ Real.exp (-p * ‖w‖ ^ 2) :=
          Real.exp_le_exp.2 (by have hsq : ‖w‖ ^ 2 < 1 := by nlinarith [hw.2, hw0]
                                nlinarith [hsq, hp0])
        calc Real.exp (-p) / 2 * (‖w‖ ^ 2)⁻¹ = (2 * ‖w‖ ^ 2)⁻¹ * Real.exp (-p) := by ring
          _ ≤ (‖w‖ ^ 2 + δ ^ 2)⁻¹ * Real.exp (-p * ‖w‖ ^ 2) :=
              mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      have hrad_ann : ∫⁻ w in {w : ℂ | δ < ‖w‖ ∧ ‖w‖ < 1},
            ENNReal.ofReal (Real.exp (-p) / 2 * ‖w‖ ^ (-2 : ℝ)) =
          ENNReal.ofReal (Real.pi * Real.exp (-p) * Real.log (1 / δ)) := by
        rw [← lintegral_indicator (measurableSet_annulus δ 1)]
        have hrew : (fun w : ℂ => {w : ℂ | δ < ‖w‖ ∧ ‖w‖ < 1}.indicator
            (fun w => ENNReal.ofReal (Real.exp (-p) / 2 * ‖w‖ ^ (-2 : ℝ))) w) =
            fun w => (Ioo δ 1).indicator
              (fun r => ENNReal.ofReal (Real.exp (-p) / 2 * r ^ (-2 : ℝ))) ‖w‖ := by
          ext w; by_cases h : δ < ‖w‖ ∧ ‖w‖ < 1 <;> simp [h, mem_Ioo]
        have hm : Measurable fun r : ℝ => (Ioo δ 1).indicator
            (fun r => ENNReal.ofReal (Real.exp (-p) / 2 * r ^ (-2 : ℝ))) r :=
          (ENNReal.measurable_ofReal.comp
            (measurable_const.mul (measurable_id.pow_const _))).indicator measurableSet_Ioo
        rw [hrew, lintegral_radial hm]
        have hIoo : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
            (Ioo δ 1).indicator (fun r => ENNReal.ofReal (Real.exp (-p) / 2 * r ^ (-2 : ℝ))) r =
            ENNReal.ofReal (Real.exp (-p) / 2 * Real.log (1 / δ)) := by
          have hset : ∀ r ∈ Ioi (0 : ℝ),
              ENNReal.ofReal r * (Ioo δ 1).indicator
                (fun r => ENNReal.ofReal (Real.exp (-p) / 2 * r ^ (-2 : ℝ))) r =
              (Ioo δ 1).indicator (fun r => ENNReal.ofReal (Real.exp (-p) / 2 * r⁻¹)) r := by
            intro r hr
            by_cases h : r ∈ Ioo δ 1
            · rw [indicator_of_mem h, indicator_of_mem h, ← ENNReal.ofReal_mul (le_of_lt hr)]
              congr 1
              rw [Real.rpow_neg hr.le, Real.rpow_two]
              have hr0 : r ≠ 0 := hr.ne'; field_simp
            · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
          rw [setLIntegral_congr_fun measurableSet_Ioi hset, lintegral_indicator measurableSet_Ioo,
            Measure.restrict_restrict measurableSet_Ioo,
            inter_eq_left.2 (show Ioo δ 1 ⊆ Ioi 0 from fun r hr => hδ.trans hr.1)]
          have hint : IntegrableOn (fun r : ℝ => Real.exp (-p) / 2 * r⁻¹) (Ioo δ 1) volume := by
            have hc : ContinuousOn (fun r : ℝ => Real.exp (-p) / 2 * r⁻¹) (Icc δ 1) :=
              continuousOn_const.mul (continuousOn_inv₀.mono fun r hr => (hδ.trans_le hr.1).ne')
            exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
          rw [← ofReal_integral_eq_lintegral_ofReal hint]
          · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ1.le,
              intervalIntegral.integral_const_mul,
              integral_inv_of_pos hδ one_pos]
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
            exact mul_nonneg (by positivity) (inv_nonneg.2 (hδ.trans hr.1).le)
        rw [hIoo, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rwa [hrad_ann] at hsub
    have hK_le : ENNReal.ofReal K ≤ ENNReal.ofReal (max K 1) :=
      ENNReal.ofReal_le_ofReal (le_max_left K 1)
    calc ENNReal.ofReal K ≤ ENNReal.ofReal (max K 1) := hK_le
      _ = ENNReal.ofReal (max K 1 ^ p) ^ (1 / p) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ (∫⁻ w : ℂ, ‖lehtoPhi p δ w‖ₑ ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal hlog_ge).trans hann_le) (by positivity)
  have hInequalities : ∀ δ : ℝ, 0 < δ →
      let M := (eLpNorm (lehtoPhi p δ) (ENNReal.ofReal p) volume).toReal
      (1 / p) * M - (1 / p) * C₁ ≤ C * ((1 - 1 / p) * M + (1 / p) * C₁ + C₂) ∧
      (1 - 1 / p) * M - C₂ ≤ C * ((1 / p) * M + C₂) := by
    intro δ hδ
    have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
    obtain ⟨ht1, hfd1, hdz1_2, hdzb1_2, ht2, hfd2, hdz2_2, hdzb2_2⟩ := lehto_regularity hp hδ
    obtain ⟨hd1, hzw1, hzbw1, -⟩ := lehtoTest_wirtinger hp hδ
    obtain ⟨hd2, hzw2, hzbw2, -⟩ := lehtoTestConj_wirtinger hp hδ
    have hB1 : beurlingTransform (wirtingerZBar (lehtoTest p δ)) =ᵐ[volume]
        wirtingerZ (lehtoTest p δ) :=
      beurlingTransform_wirtinger ht1 hd1 hfd1 hdz1_2 hdzb1_2
    have hB2 : beurlingTransform (wirtingerZBar (lehtoTestConj p δ)) =ᵐ[volume]
        wirtingerZ (lehtoTestConj p δ) :=
      beurlingTransform_wirtinger ht2 hd2 hfd2 hdz2_2 hdzb2_2
    have hbound1 := hB (wirtingerZBar (lehtoTest p δ)) hdzb1_2.aestronglyMeasurable
    rw [eLpNorm_congr_ae hB1] at hbound1
    have hbound2 := hB (wirtingerZBar (lehtoTestConj p δ)) hdzb2_2.aestronglyMeasurable
    rw [eLpNorm_congr_ae hB2] at hbound2
    set Φ := lehtoPhi p δ
    set E₁ := fun w : ℂ => δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ * Φ w
    set E₂ := fun w : ℂ => ‖w‖ ^ 2 * Φ w
    have hE1_cont : Continuous E₁ :=
      (continuous_const.mul ((continuous_norm.pow 2 |>.add continuous_const).inv₀ fun w =>
        show ‖w‖ ^ 2 + δ ^ 2 ≠ 0 by positivity)).mul (hΦ_cont δ hδ)
    have hE2_cont : Continuous E₂ := (continuous_norm.pow 2).mul (hΦ_cont δ hδ)
    have hnorm_dz1 : ∀ w, ‖wirtingerZ (lehtoTest p δ) w‖ =
        (1 / p) * Φ w - (1 / p) * E₁ w + E₂ w := by
      intro w
      rw [hzw1, norm_mul, norm_pow, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        lehtoPsiDeriv]
      have hphi_nn : 0 ≤ Φ w := by unfold Φ lehtoPhi; positivity
      have hneg : -(1 / p) * (‖w‖ ^ 2 + δ ^ 2)⁻¹ - 1 ≤ 0 := by
        have : 0 ≤ 1 / p * (‖w‖ ^ 2 + δ ^ 2)⁻¹ := by positivity
        linarith
      rw [abs_mul, abs_of_nonpos hneg, abs_of_nonneg hphi_nn]
      have hfrac : ‖w‖ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ = 1 - δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ := by
        have hpos : ‖w‖ ^ 2 + δ ^ 2 ≠ 0 := by positivity
        field_simp; ring
      calc ‖w‖ ^ 2 * (-(-(1 / p) * (‖w‖ ^ 2 + δ ^ 2)⁻¹ - 1) * Φ w)
          = (1 / p) * (‖w‖ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹) * Φ w + ‖w‖ ^ 2 * Φ w := by ring
        _ = (1 / p) * (1 - δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹) * Φ w + ‖w‖ ^ 2 * Φ w := by rw [hfrac]
        _ = (1 / p) * Φ w - (1 / p) * E₁ w + E₂ w := by simp only [E₁, E₂]; ring
    have hnorm_dzb1 : ∀ w, ‖wirtingerZBar (lehtoTest p δ) w‖ =
        |(1 - 1 / p) * Φ w + (1 / p) * E₁ w - E₂ w| := by
      intro w
      rw [hzbw1, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        lehtoPsiDeriv]
      have hfrac : ‖w‖ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ = 1 - δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹ := by
        have hpos : ‖w‖ ^ 2 + δ ^ 2 ≠ 0 := by positivity
        field_simp; ring
      congr 1
      calc Φ w + ‖w‖ ^ 2 * ((-(1 / p) * (‖w‖ ^ 2 + δ ^ 2)⁻¹ - 1) * Φ w)
          = Φ w - (1 / p) * (‖w‖ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹) * Φ w - ‖w‖ ^ 2 * Φ w := by ring
        _ = Φ w - (1 / p) * (1 - δ ^ 2 * (‖w‖ ^ 2 + δ ^ 2)⁻¹) * Φ w - ‖w‖ ^ 2 * Φ w := by
            rw [hfrac]
        _ = (1 - 1 / p) * Φ w + (1 / p) * E₁ w - E₂ w := by simp only [E₁, E₂]; ring
    have hnorm_eq_symm1 : eLpNorm (wirtingerZ (lehtoTestConj p δ)) (ENNReal.ofReal p) volume =
        eLpNorm (wirtingerZBar (lehtoTest p δ)) (ENNReal.ofReal p) volume :=
      eLpNorm_congr_ae (Eventually.of_forall fun w => by rw [hzw2, hzbw1])
    have hnorm_eq_symm2 : eLpNorm (wirtingerZBar (lehtoTestConj p δ)) (ENNReal.ofReal p) volume =
        eLpNorm (wirtingerZ (lehtoTest p δ)) (ENNReal.ofReal p) volume :=
      eLpNorm_congr_norm_ae hdzb2_2.aestronglyMeasurable hdz1_2.aestronglyMeasurable
        (Eventually.of_forall fun w => by
          rw [hzbw2, hzw1, norm_mul, norm_mul, norm_pow, norm_pow, RCLike.norm_conj])
    have hM_nn : ∀ w, 0 ≤ Φ w := fun w => by unfold Φ lehtoPhi; positivity
    have hE1_nn : ∀ w, 0 ≤ E₁ w := fun w => mul_nonneg (by positivity) (hM_nn w)
    have hE2_nn : ∀ w, 0 ≤ E₂ w := fun w => mul_nonneg (sq_nonneg _) (hM_nn w)
    have h1mp : 0 ≤ 1 - 1 / p := by rw [sub_nonneg, div_le_one hp0]; linarith
    have hlo1 : ENNReal.ofReal (1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume ≤
        eLpNorm (wirtingerZ (lehtoTest p δ)) (ENNReal.ofReal p) volume +
          ENNReal.ofReal (1 / p) * ENNReal.ofReal C₁ := by
      have hpt : ∀ w, ‖((1 / p) • Φ) w‖ ≤
          ‖wirtingerZ (lehtoTest p δ) w‖ + ‖((1 / p) • E₁) w‖ := by
        intro w
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hM_nn w)),
          Real.norm_of_nonneg (mul_nonneg (by positivity) (hE1_nn w)), hnorm_dz1 w]
        linarith [hE2_nn w]
      calc ENNReal.ofReal (1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume
          = eLpNorm ((1 / p) • Φ) (ENNReal.ofReal p) volume := by
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
        _ ≤ eLpNorm (fun w => ‖wirtingerZ (lehtoTest p δ) w‖ + ‖((1 / p) • E₁) w‖)
              (ENNReal.ofReal p) volume :=
            eLpNorm_mono_real ((hΦ_cont δ hδ).const_smul (1 / p)).aestronglyMeasurable hpt
        _ ≤ eLpNorm (fun w => ‖wirtingerZ (lehtoTest p δ) w‖) (ENNReal.ofReal p) volume +
              eLpNorm (fun w => ‖((1 / p) • E₁) w‖) (ENNReal.ofReal p) volume :=
            eLpNorm_add_le h1p
        _ = eLpNorm (wirtingerZ (lehtoTest p δ)) (ENNReal.ofReal p) volume +
              ENNReal.ofReal (1 / p) * eLpNorm E₁ (ENNReal.ofReal p) volume := by
            rw [eLpNorm_norm _ hdz1_2.aestronglyMeasurable,
              eLpNorm_norm _ (hE1_cont.const_smul (1 / p)).aestronglyMeasurable,
              eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
        _ ≤ eLpNorm (wirtingerZ (lehtoTest p δ)) (ENNReal.ofReal p) volume +
              ENNReal.ofReal (1 / p) * ENNReal.ofReal C₁ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (hE1_eLp δ hδ) zero_le)
    have hhi1 : eLpNorm (wirtingerZBar (lehtoTest p δ)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (1 - 1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume +
          ENNReal.ofReal (1 / p) * ENNReal.ofReal C₁ + ENNReal.ofReal C₂ := by
      have hpt : ∀ w, ‖wirtingerZBar (lehtoTest p δ) w‖ ≤
          (‖((1 - 1 / p) • Φ) w‖ + ‖((1 / p) • E₁) w‖) + ‖E₂ w‖ := by
        intro w
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hnorm_dzb1 w, Real.norm_of_nonneg (mul_nonneg h1mp (hM_nn w)),
          Real.norm_of_nonneg (mul_nonneg (by positivity) (hE1_nn w)),
          Real.norm_of_nonneg (hE2_nn w)]
        exact (abs_sub _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add
            (le_of_eq (abs_of_nonneg (mul_nonneg h1mp (hM_nn w))))
            (le_of_eq (abs_of_nonneg (mul_nonneg (by positivity) (hE1_nn w))))))
          (le_of_eq (abs_of_nonneg (hE2_nn w))))
      have htri : eLpNorm (fun w => (‖((1 - 1 / p) • Φ) w‖ + ‖((1 / p) • E₁) w‖) + ‖E₂ w‖)
            (ENNReal.ofReal p) volume ≤
          eLpNorm (fun w => ‖((1 - 1 / p) • Φ) w‖) (ENNReal.ofReal p) volume +
            eLpNorm (fun w => ‖((1 / p) • E₁) w‖) (ENNReal.ofReal p) volume +
            eLpNorm (fun w => ‖E₂ w‖) (ENNReal.ofReal p) volume :=
        (eLpNorm_add_le h1p).trans (add_le_add (eLpNorm_add_le h1p) le_rfl)
      calc eLpNorm (wirtingerZBar (lehtoTest p δ)) (ENNReal.ofReal p) volume
          ≤ eLpNorm (fun w => (‖((1 - 1 / p) • Φ) w‖ + ‖((1 / p) • E₁) w‖) + ‖E₂ w‖)
              (ENNReal.ofReal p) volume := eLpNorm_mono_real hdzb1_2.aestronglyMeasurable hpt
        _ ≤ eLpNorm (fun w => ‖((1 - 1 / p) • Φ) w‖) (ENNReal.ofReal p) volume +
              eLpNorm (fun w => ‖((1 / p) • E₁) w‖) (ENNReal.ofReal p) volume +
              eLpNorm (fun w => ‖E₂ w‖) (ENNReal.ofReal p) volume := htri
        _ = ENNReal.ofReal (1 - 1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume +
              ENNReal.ofReal (1 / p) * eLpNorm E₁ (ENNReal.ofReal p) volume +
              eLpNorm E₂ (ENNReal.ofReal p) volume := by
            rw [eLpNorm_norm _ ((hΦ_cont δ hδ).const_smul (1 - 1 / p)).aestronglyMeasurable,
              eLpNorm_norm _ (hE1_cont.const_smul (1 / p)).aestronglyMeasurable,
              eLpNorm_norm _ hE2_cont.aestronglyMeasurable,
              eLpNorm_const_smul, eLpNorm_const_smul,
              Real.eNorm_eq_ofReal h1mp, Real.eNorm_eq_ofReal (by positivity)]
        _ ≤ ENNReal.ofReal (1 - 1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume +
              ENNReal.ofReal (1 / p) * ENNReal.ofReal C₁ + ENNReal.ofReal C₂ :=
            add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hE1_eLp δ hδ) zero_le))
              (hE2_eLp δ hδ)
    have hlo2 : ENNReal.ofReal (1 - 1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume ≤
        eLpNorm (wirtingerZBar (lehtoTest p δ)) (ENNReal.ofReal p) volume + ENNReal.ofReal C₂ := by
      have hpt : ∀ w, ‖((1 - 1 / p) • Φ) w‖ ≤ ‖wirtingerZBar (lehtoTest p δ) w‖ + ‖E₂ w‖ := by
        intro w
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [Real.norm_of_nonneg (mul_nonneg h1mp (hM_nn w)), Real.norm_of_nonneg (hE2_nn w),
          hnorm_dzb1 w]
        have h := le_abs_self ((1 - 1 / p) * Φ w + (1 / p) * E₁ w - E₂ w)
        linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / p) (hE1_nn w)]
      calc ENNReal.ofReal (1 - 1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume
          = eLpNorm ((1 - 1 / p) • Φ) (ENNReal.ofReal p) volume := by
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal h1mp]
        _ ≤ eLpNorm (fun w => ‖wirtingerZBar (lehtoTest p δ) w‖ + ‖E₂ w‖)
              (ENNReal.ofReal p) volume :=
            eLpNorm_mono_real ((hΦ_cont δ hδ).const_smul (1 - 1 / p)).aestronglyMeasurable hpt
        _ ≤ eLpNorm (fun w => ‖wirtingerZBar (lehtoTest p δ) w‖) (ENNReal.ofReal p) volume +
              eLpNorm (fun w => ‖E₂ w‖) (ENNReal.ofReal p) volume :=
            eLpNorm_add_le h1p
        _ = eLpNorm (wirtingerZBar (lehtoTest p δ)) (ENNReal.ofReal p) volume +
              eLpNorm E₂ (ENNReal.ofReal p) volume := by
            rw [eLpNorm_norm _ hdzb1_2.aestronglyMeasurable,
              eLpNorm_norm _ hE2_cont.aestronglyMeasurable]
        _ ≤ eLpNorm (wirtingerZBar (lehtoTest p δ)) (ENNReal.ofReal p) volume + ENNReal.ofReal C₂ :=
            add_le_add le_rfl (hE2_eLp δ hδ)
    have hhi2 : eLpNorm (wirtingerZ (lehtoTest p δ)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume + ENNReal.ofReal C₂ := by
      have hpt : ∀ w, ‖wirtingerZ (lehtoTest p δ) w‖ ≤ ‖((1 / p) • Φ) w‖ + ‖E₂ w‖ := by
        intro w
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hnorm_dz1 w, Real.norm_of_nonneg (mul_nonneg (by positivity) (hM_nn w)),
          Real.norm_of_nonneg (hE2_nn w)]
        linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / p) (hE1_nn w)]
      calc eLpNorm (wirtingerZ (lehtoTest p δ)) (ENNReal.ofReal p) volume
          ≤ eLpNorm (fun w => ‖((1 / p) • Φ) w‖ + ‖E₂ w‖) (ENNReal.ofReal p) volume :=
            eLpNorm_mono_real hdz1_2.aestronglyMeasurable hpt
        _ ≤ eLpNorm (fun w => ‖((1 / p) • Φ) w‖) (ENNReal.ofReal p) volume +
              eLpNorm (fun w => ‖E₂ w‖) (ENNReal.ofReal p) volume :=
            eLpNorm_add_le h1p
        _ = ENNReal.ofReal (1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume +
              eLpNorm E₂ (ENNReal.ofReal p) volume := by
            rw [eLpNorm_norm _ ((hΦ_cont δ hδ).const_smul (1 / p)).aestronglyMeasurable,
              eLpNorm_norm _ hE2_cont.aestronglyMeasurable,
              eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
        _ ≤ ENNReal.ofReal (1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume + ENNReal.ofReal C₂ :=
            add_le_add le_rfl (hE2_eLp δ hδ)
    have hMfin := hM_fin δ hδ
    set M : ℝ := (eLpNorm Φ (ENNReal.ofReal p) volume).toReal
    have hM_eq : eLpNorm Φ (ENNReal.ofReal p) volume = ENNReal.ofReal M :=
      (ENNReal.ofReal_toReal hMfin).symm
    have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
    constructor
    · have hcomb : ENNReal.ofReal (1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C *
            (ENNReal.ofReal (1 - 1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume +
              ENNReal.ofReal (1 / p) * ENNReal.ofReal C₁ + ENNReal.ofReal C₂) +
            ENNReal.ofReal (1 / p) * ENNReal.ofReal C₁ :=
        hlo1.trans (add_le_add (hbound1.trans (mul_le_mul_of_nonneg_left hhi1 zero_le)) le_rfl)
      rw [hM_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul h1mp,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (mul_nonneg h1mp hM_nonneg) (by positivity),
        ← ENNReal.ofReal_add (by positivity) hC₂_nonneg,
        ← ENNReal.ofReal_mul hC,
        ← ENNReal.ofReal_add (by positivity) (by positivity)] at hcomb
      have hR := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcomb
      linarith
    · have hcomb : ENNReal.ofReal (1 - 1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal C *
            (ENNReal.ofReal (1 / p) * eLpNorm Φ (ENNReal.ofReal p) volume + ENNReal.ofReal C₂) +
            ENNReal.ofReal C₂ := by
        rw [← hnorm_eq_symm1] at hlo2
        rw [hnorm_eq_symm2] at hbound2
        exact hlo2.trans (add_le_add (hbound2.trans (mul_le_mul_of_nonneg_left hhi2 zero_le))
          le_rfl)
      rw [hM_eq, ← ENNReal.ofReal_mul h1mp, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) hC₂_nonneg,
        ← ENNReal.ofReal_mul hC,
        ← ENNReal.ofReal_add (by positivity) hC₂_nonneg] at hcomb
      have hR := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcomb
      linarith
  have hbound_inv : 1 / (p - 1) ≤ C := by
    by_contra hlt
    push Not at hlt
    set gap : ℝ := 1 / p - C * (1 - 1 / p)
    have hgap : 0 < gap := by
      have h1 : C * (p - 1) < 1 := by rwa [lt_div_iff₀ hp1] at hlt
      have h2 : gap = (1 - C * (p - 1)) / p := by dsimp only [gap]; field_simp [hp0.ne']
      rw [h2]; exact div_pos (by linarith) hp0
    set B : ℝ := (C * ((1 / p) * C₁ + C₂) + (1 / p) * C₁) / gap + 1
    obtain ⟨δ, hδ, hδB⟩ := hM_blowup B
    have hMge : B ≤ (eLpNorm (lehtoPhi p δ) (ENNReal.ofReal p) volume).toReal := by
      have h := ENNReal.toReal_mono (hM_fin δ hδ) hδB
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
    have hI := (hInequalities δ hδ).1
    have h1 : gap * (eLpNorm (lehtoPhi p δ) (ENNReal.ofReal p) volume).toReal ≤
        C * ((1 / p) * C₁ + C₂) + (1 / p) * C₁ := by dsimp [gap]; linarith
    have h2 : gap * B > C * ((1 / p) * C₁ + C₂) + (1 / p) * C₁ := by
      dsimp [B]; rw [mul_add, mul_div_cancel₀ _ hgap.ne']; linarith
    nlinarith
  have hbound_lin : p - 1 ≤ C := by
    by_contra hlt
    push Not at hlt
    set gap : ℝ := (1 - 1 / p) - C * (1 / p)
    have hgap : 0 < gap := by
      have h2 : gap = (p - 1 - C) / p := by dsimp only [gap]; field_simp [hp0.ne']
      rw [h2]; exact div_pos (by linarith) hp0
    set B : ℝ := ((C + 1) * C₂) / gap + 1
    obtain ⟨δ, hδ, hδB⟩ := hM_blowup B
    have hMge : B ≤ (eLpNorm (lehtoPhi p δ) (ENNReal.ofReal p) volume).toReal := by
      have h := ENNReal.toReal_mono (hM_fin δ hδ) hδB
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
    have hI := (hInequalities δ hδ).2
    have h1 : gap * (eLpNorm (lehtoPhi p δ) (ENNReal.ofReal p) volume).toReal ≤ (C + 1) * C₂ := by
      dsimp [gap]; linarith
    have h2 : gap * B > (C + 1) * C₂ := by
      dsimp [B]; rw [mul_add, mul_div_cancel₀ _ hgap.ne']; linarith
    nlinarith
  rw [pstar, ← max_sub_sub_right]
  refine max_le hbound_lin ?_
  have heq : p / (p - 1) - 1 = 1 / (p - 1) := by
    have hne : p - 1 ≠ 0 := hp1.ne'; field_simp; ring
  rw [heq]; exact hbound_inv

/-- **Lehto's sharp lower bound.** For every `p > 1`, `p* - 1 ≤ beurlingNorm p`. -/
public theorem lehtoLowerBound : ∀ p : ℝ, 1 < p → pstar p - 1 ≤ beurlingNorm p := by
  intro p hp
  rw [beurlingNorm]
  obtain ⟨C₀, hC₀, hB₀⟩ := exists_isBound hp
  refine le_csInf ⟨C₀, hC₀, hB₀⟩ ?_
  rintro C ⟨hC, hB⟩
  exact pstar_sub_one_le_of_isBound hp hC hB

/-- **The `L²` norm of the Beurling--Ahlfors transform equals `1`.** -/
public theorem l2Norm : beurlingNorm 2 = 1 := by
  refine le_antisymm (beurlingNorm_le_of_isBound zero_le_one isBound_two_one) ?_
  have h := lehtoLowerBound 2 (by norm_num)
  rw [pstar_two] at h
  linarith

end MathlibExt.Analysis.BeurlingAhlforsL2Lehto
