/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.Lattice
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum


/-!
# Laughlin histogram equalization for optimal noiseless neural coding

The definitions `WantedExt.Biology.LaughlinHistogramEqualizationWanted.cdf`,
`WantedExt.Biology.LaughlinHistogramEqualizationWanted.pushDensity`,
`WantedExt.Biology.LaughlinHistogramEqualizationWanted.diffEntropyExt`,
`WantedExt.Biology.LaughlinHistogramEqualizationWanted.stimulusMeasure`,
`WantedExt.Biology.LaughlinHistogramEqualizationWanted.responseMeasure`, and
`WantedExt.Biology.LaughlinHistogramEqualizationWanted.uniformMeasure` describe the
stimulus distribution, response density, extended entropy, and probability laws.

## Main results

`WantedExt.Biology.LaughlinHistogramEqualizationWanted.laughlin_histogram_equalization`
proves the density transformation and the entropy characterization of histogram equalization
for a continuous positive integrable stimulus density of mass one on a nonempty open
order-connected interval. The response is a strictly increasing `C¹` bijection onto a positive
bounded output range, has positive derivative, and has an explicit inverse satisfying both
inverse identities and the mapping condition. The response density is continuous, positive,
integrable, and normalized, and its measure is the pushforward stimulus law. Extended entropy
is bounded by the logarithm of the output range, with equality precisely for the scaled CDF;
in that case the response density is constant and the response law is uniform.

The private lemmas
`WantedExt.Biology.LaughlinHistogramEqualizationWanted.inverse_continuousOn`,
`WantedExt.Biology.LaughlinHistogramEqualizationWanted.entropy_bound_uniform`, and
`WantedExt.Biology.LaughlinHistogramEqualizationWanted.cdf_hasDerivAt` establish inverse
continuity, the entropy bound with its constant-density equality case, and the CDF derivative.
The proof uses one-dimensional change of variables, the nonnegativity and zero characterization
of `InformationTheory.klFun`, and the fundamental theorem of calculus.

Sources: S. Laughlin, "A simple coding procedure enhances a neuron's information capacity,"
Zeitschrift für Naturforschung C 36(9–10) (1981), 910–912,
https://doi.org/10.1515/znc-1981-9-1040; P. Dayan and L. F. Abbott, Theoretical Neuroscience,
MIT Press, 2001, Ch. 4, §4.2, https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/.
-/

@[expose] public section

namespace WantedExt.Biology.LaughlinHistogramEqualizationWanted

open MeasureTheory

/-- The stimulus cumulative distribution function `F(s) = ∫_{(-∞, s] ∩ I} p(u) du`,
as the set integral of the density `p` over `Set.Iic s ∩ I`; `inf I` may be `-∞`. -/
noncomputable def cdf (p : ℝ → ℝ) (I : Set ℝ) (s : ℝ) : ℝ :=
  ∫ u in Set.Iic s ∩ I, p u

/-- The change-of-variables response density `p_Y(y) = p(g⁻¹(y)) / g'(g⁻¹(y))`
of the transformed response `Y = g(S)` on `(0, Rmax)`. -/
noncomputable def pushDensity (p g ginv : ℝ → ℝ) (y : ℝ) : ℝ :=
  p (ginv y) / deriv g (ginv y)

/-- The extended differential entropy of a response density `q` on `(0, Rmax)`,
`(∫⁻ (-(q log q))₊) - (∫⁻ (q log q)₊)` in `EReal`. It is `⊥` (`-∞`) when
`∫⁻ (q log q)₊ = ∞`, so no finite-entropy hypothesis is needed. -/
noncomputable def diffEntropyExt (q : ℝ → ℝ) (Rmax : ℝ) : EReal :=
  (∫⁻ y in Set.Ioo 0 Rmax, ENNReal.ofReal (-(q y * Real.log (q y)))).toEReal -
  (∫⁻ y in Set.Ioo 0 Rmax, ENNReal.ofReal (q y * Real.log (q y))).toEReal

/-- The stimulus law: Lebesgue measure restricted to `I` with density `p`. -/
noncomputable def stimulusMeasure (p : ℝ → ℝ) (I : Set ℝ) : Measure ℝ :=
  (volume.restrict I).withDensity (fun s => ENNReal.ofReal (p s))

/-- The response law candidate: Lebesgue measure on `(0, Rmax)` with density
`pushDensity p g ginv`. -/
noncomputable def responseMeasure (p g ginv : ℝ → ℝ) (Rmax : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo 0 Rmax)).withDensity
    (fun y => ENNReal.ofReal (pushDensity p g ginv y))

/-- The uniform law on `(0, Rmax)` with constant density `1 / Rmax`. -/
noncomputable def uniformMeasure (Rmax : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo 0 Rmax)).withDensity
    (fun _ => ENNReal.ofReal (1 / Rmax))

private lemma inverse_continuousOn
    (I : Set ℝ) (hI : IsOpen I) (R : ℝ) (g gi : ℝ → ℝ)
    (hm : StrictMonoOn g I)
    (hmap : ∀ s ∈ I, g s ∈ Set.Ioo 0 R)
    (himap : ∀ y ∈ Set.Ioo 0 R, gi y ∈ I)
    (hl : ∀ s ∈ I, gi (g s) = s)
    (hr : ∀ y ∈ Set.Ioo 0 R, g (gi y) = y) :
    ContinuousOn gi (Set.Ioo 0 R) := by
  have hi : StrictMonoOn gi (Set.Ioo 0 R) := by
    intro x hx y hy hxy
    apply (hm.lt_iff_lt (himap x hx) (himap y hy)).mp
    simpa only [hr x hx, hr y hy] using hxy
  have himage : gi '' Set.Ioo 0 R = I := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact himap y hy
    · intro s hs
      exact ⟨g s, hmap s hs, hl s hs⟩
  intro y hy
  apply ContinuousAt.continuousWithinAt
  apply hi.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds hy)
  rw [himage]
  exact hI.mem_nhds (himap y hy)

private lemma entropy_bound_uniform
    (q : ℝ → ℝ) (R : ℝ) (hR : 0 < R)
    (hc : ContinuousOn q (Set.Ioo 0 R))
    (hp : ∀ y ∈ Set.Ioo 0 R, 0 < q y)
    (hi : IntegrableOn q (Set.Ioo 0 R))
    (hprob : ∫ y in Set.Ioo 0 R, q y = 1) :
    diffEntropyExt q R ≤ (Real.log R : EReal) ∧
      (diffEntropyExt q R = (Real.log R : EReal) ↔
        ∀ y ∈ Set.Ioo 0 R, q y = 1 / R) := by
  let J := Set.Ioo 0 R
  let f := fun y => q y * Real.log (q y)
  have hf_cont : ContinuousOn f J := hc.mul (hc.log (fun y hy => ne_of_gt (hp y hy)))
  have hn_meas : AEStronglyMeasurable (fun y => max (-f y) 0) (volume.restrict J) :=
    (hf_cont.neg.sup continuousOn_const).aestronglyMeasurable measurableSet_Ioo
  have hn_int : IntegrableOn (fun y => max (-f y) 0) J := by
    apply (integrable_const (1 : ℝ)).mono' hn_meas
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    apply max_le
    · have hb := Real.negMulLog_le_one_sub_self (hp y hy).le
      change -(q y * Real.log (q y)) ≤ 1
      simpa only [Real.negMulLog, neg_mul] using hb.trans (by linarith [hp y hy])
    · norm_num
  have hunif_int : (∀ y ∈ J, q y = 1 / R) → IntegrableOn f J := by
    intro hu
    apply (integrable_const ((1 / R) * Real.log (1 / R))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    simp only [f, hu y hy]
  by_cases hf_int : IntegrableOn f J
  · have hH : diffEntropyExt q R = (-(∫ y in J, f y) : ℝ) := by
      unfold diffEntropyExt
      change (∫⁻ y in J, ENNReal.ofReal (-f y)).toEReal -
        (∫⁻ y in J, ENNReal.ofReal (f y)).toEReal = ↑(-(∫ y in J, f y))
      have hnfin : (∫⁻ y in J, ENNReal.ofReal (-f y)) ≠ ⊤ :=
        ne_of_lt hf_int.neg.lintegral_lt_top
      rw [← EReal.coe_ennreal_toReal hnfin,
        ← EReal.coe_ennreal_toReal (ne_of_lt hf_int.lintegral_lt_top),
        ← EReal.coe_sub]
      congr 1
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf_int]
      ring
    let k := fun y => InformationTheory.klFun (R * q y)
    have hk_eq : ∀ y ∈ J,
        k y = R * f y + (R * Real.log R - R) * q y + 1 := by
      intro y hy
      dsimp [k, f]
      rw [InformationTheory.klFun_apply,
        Real.log_mul (ne_of_gt hR) (ne_of_gt (hp y hy))]
      ring
    have hk_int : IntegrableOn k J := by
      apply ((hf_int.const_mul R).add (hi.const_mul (R * Real.log R - R))).add
        (integrable_const 1) |>.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact (hk_eq y hy).symm
    have hk_integral : (∫ y in J, k y) = R * ((∫ y in J, f y) + Real.log R) := by
      have hsum : IntegrableOn (fun y => R * f y + (R * Real.log R - R) * q y) J :=
        (hf_int.const_mul R).add (hi.const_mul _)
      rw [setIntegral_congr_fun measurableSet_Ioo hk_eq,
        integral_add hsum (integrable_const 1),
        integral_add (hf_int.const_mul R) (hi.const_mul _),
        integral_const_mul, integral_const_mul, hprob, integral_const]
      simp only [Measure.restrict_apply_univ, Measure.real, J, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hR.le, smul_eq_mul]
      ring
    have hk_nonneg : ∀ᵐ y ∂volume.restrict J, 0 ≤ k y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact InformationTheory.klFun_nonneg (mul_pos hR (hp y hy)).le
    have hbound : -(∫ y in J, f y) ≤ Real.log R := by
      have hn := integral_nonneg_of_ae hk_nonneg
      rw [hk_integral] at hn
      have := (mul_nonneg_iff_of_pos_left hR).mp hn
      linarith
    refine ⟨by rw [hH]; exact EReal.coe_le_coe_iff.mpr hbound, ?_⟩
    constructor
    · intro h
      have he : -(∫ y in J, f y) = Real.log R := by
        exact EReal.coe_injective (hH.symm.trans h)
      have hk_zero : ∫ y in J, k y = 0 := by
        rw [hk_integral, show (∫ y in J, f y) + Real.log R = 0 by linarith, mul_zero]
      have hae := (integral_eq_zero_iff_of_nonneg_ae hk_nonneg hk_int).mp hk_zero
      have hqae : q =ᵐ[volume.restrict J] fun _ => 1 / R := by
        filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with y hy hyJ
        have ht := (InformationTheory.klFun_eq_zero_iff (mul_pos hR (hp y hyJ)).le).mp hy
        apply (eq_div_iff (ne_of_gt hR)).mpr
        simpa only [mul_comm] using ht
      exact Measure.eqOn_open_of_ae_eq hqae isOpen_Ioo hc continuousOn_const
    · intro hu
      have hk_zero : ∫ y in J, k y = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        dsimp [k]
        rw [hu y hy, mul_one_div_cancel (ne_of_gt hR), InformationTheory.klFun_one]
      rw [hk_integral] at hk_zero
      have he : -(∫ y in J, f y) = Real.log R := by
        have := (mul_eq_zero.mp hk_zero).resolve_left (ne_of_gt hR)
        linarith
      rw [hH, he]
  · have hp_int : ¬ IntegrableOn (fun y => max (f y) 0) J := by
      intro h
      apply hf_int
      apply (h.sub hn_int).congr
      filter_upwards with y
      change max (f y) 0 - max (-f y) 0 = f y
      by_cases hy : 0 ≤ f y
      · rw [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy), sub_zero]
      · rw [max_eq_right (le_of_not_ge hy), max_eq_left (neg_nonneg.mpr (le_of_not_ge hy))]
        ring
    have htop : (∫⁻ y in J, ENNReal.ofReal (f y)) = ⊤ := by
      by_contra h
      apply hp_int
      apply (lintegral_ofReal_ne_top_iff_integrable
        ((hf_cont.sup continuousOn_const).aestronglyMeasurable measurableSet_Ioo)
        (Filter.Eventually.of_forall (fun y => le_max_right (f y) 0))).mp
      have hof : ∀ y, ENNReal.ofReal (max (f y) 0) = ENNReal.ofReal (f y) := by
        intro y
        rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (zero_le : (0 : ENNReal) ≤ _)]
      simpa only [hof] using h
    have hbot : diffEntropyExt q R = ⊥ := by
      unfold diffEntropyExt
      rw [htop]
      exact EReal.sub_top _
    refine ⟨by rw [hbot]; exact bot_le, ?_⟩
    constructor
    · intro h
      simp only [hbot, EReal.bot_ne_coe] at h
    · intro hu
      exact (hf_int (hunif_int hu)).elim

private lemma cdf_hasDerivAt
    (I : Set ℝ) (hI : IsOpen I) (p : ℝ → ℝ)
    (hc : ContinuousOn p I) (hi : IntegrableOn p I)
    (s : ℝ) (hs : s ∈ I) : HasDerivAt (cdf p I) (p s) s := by
  let P := I.indicator p
  have hP : Integrable P := (integrable_indicator_iff hI.measurableSet).mpr hi
  have hcdf : ∀ t, cdf p I t = ∫ u in Set.Iic t, P u := by
    intro t
    dsimp only [P]
    rw [integral_indicator hI.measurableSet, Measure.restrict_restrict hI.measurableSet]
    simp only [cdf, Set.inter_comm]
  have hlocal : P =ᶠ[nhds s] p := by
    filter_upwards [hI.mem_nhds hs] with t ht
    exact Set.indicator_of_mem ht p
  have hcont : ContinuousAt P s :=
    ((hc s hs).continuousAt (hI.mem_nhds hs)).congr_of_eventuallyEq hlocal
  have hd := intervalIntegral.integral_hasDerivAt_right (a := s)
    hP.intervalIntegrable hP.aestronglyMeasurable.stronglyMeasurableAtFilter hcont
  have heq : cdf p I =ᶠ[nhds s] fun t => (∫ u in s..t, P u) + cdf p I s := by
    apply Filter.Eventually.of_forall
    intro t
    dsimp only
    rw [hcdf t, hcdf s, ← intervalIntegral.integral_Iic_sub_Iic
      hP.integrableOn hP.integrableOn, sub_add_cancel]
  simpa only [P, Set.indicator_of_mem hs] using
    (hd.add_const (cdf p I s)).congr_of_eventuallyEq heq

/-- **Laughlin histogram-equalization theorem for optimal noiseless neural coding.**
For a continuous scalar stimulus on an open interval with continuous strictly positive density,
mapped noiselessly through a `C¹` strictly increasing bijection with positive derivative onto a
bounded firing-rate range `(0, Rmax)`, the extended differential entropy of the output is uniquely
maximized by the scaled cumulative distribution function of the stimulus.

The stimulus interval is an arbitrary nonempty open interval `I` (possibly unbounded);
the integrability and probability-mass (`∫ p = 1`) hypotheses supply the finiteness,
measurability and normalization the terse page leaves implicit. The entropy is
extended-valued so the bound holds without a finite-entropy hypothesis, and the
pushforward equality identifies the Jacobian candidate as the law of `Y = g(S)`.

Sources: S. Laughlin, "A simple coding procedure enhances a neuron's information capacity,"
Zeitschrift für Naturforschung C 36(9–10) (1981), 910–912,
https://doi.org/10.1515/znc-1981-9-1040; P. Dayan and L. F. Abbott, Theoretical Neuroscience,
MIT Press, 2001, Ch. 4, §4.2, https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/. -/
public theorem laughlin_histogram_equalization
    (I : Set ℝ) (hI_open : IsOpen I) (hI_conn : I.OrdConnected)
    (hI_nonempty : I.Nonempty)
    (p : ℝ → ℝ)
    (hp_cont : ContinuousOn p I)
    (hp_pos : ∀ s ∈ I, 0 < p s)
    (hp_int : IntegrableOn p I)
    (hp_prob : ∫ s in I, p s = 1)
    (Rmax : ℝ) (hR : 0 < Rmax)
    (g ginv : ℝ → ℝ)
    (hg_diff : ContDiffOn ℝ 1 g I)
    (hg_mono : StrictMonoOn g I)
    (hg_maps : ∀ s ∈ I, g s ∈ Set.Ioo 0 Rmax)
    (hg_surj : ∀ y ∈ Set.Ioo 0 Rmax, ∃ s ∈ I, g s = y)
    (hg_deriv : ∀ s ∈ I, 0 < deriv g s)
    (hginv_maps : ∀ y ∈ Set.Ioo 0 Rmax, ginv y ∈ I)
    (hginv_left : ∀ s ∈ I, ginv (g s) = s)
    (hginv_right : ∀ y ∈ Set.Ioo 0 Rmax, g (ginv y) = y) :
    ContinuousOn (pushDensity p g ginv) (Set.Ioo 0 Rmax) ∧
    (∀ y ∈ Set.Ioo 0 Rmax, 0 < pushDensity p g ginv y) ∧
    (∀ s ∈ I, pushDensity p g ginv (g s) = p s / deriv g s) ∧
    IntegrableOn (pushDensity p g ginv) (Set.Ioo 0 Rmax) ∧
    (∫ y in Set.Ioo 0 Rmax, pushDensity p g ginv y = 1) ∧
    (Measure.map g (stimulusMeasure p I) =
      responseMeasure p g ginv Rmax) ∧
    diffEntropyExt (pushDensity p g ginv) Rmax ≤ (Real.log Rmax : EReal) ∧
    (diffEntropyExt (pushDensity p g ginv) Rmax = (Real.log Rmax : EReal) ↔
      ∀ s ∈ I, g s = Rmax * cdf p I s) ∧
    ((∀ s ∈ I, g s = Rmax * cdf p I s) →
      (∀ y ∈ Set.Ioo 0 Rmax, pushDensity p g ginv y = 1 / Rmax) ∧
      Measure.map g (stimulusMeasure p I) = uniformMeasure Rmax)
    := by
  have hI_meas : MeasurableSet I := hI_conn.measurableSet
  have hR_image : 0 < Rmax := by
    obtain ⟨s, hs⟩ := hI_nonempty
    exact (hg_maps s hs).1.trans (hg_maps s hs).2
  have hi_cont := inverse_continuousOn I hI_open Rmax g ginv hg_mono hg_maps
    hginv_maps hginv_left hginv_right
  have hd_cont := hg_diff.continuousOn_deriv_of_isOpen hI_open (by norm_num)
  have hq_cont : ContinuousOn (pushDensity p g ginv) (Set.Ioo 0 Rmax) :=
    (hp_cont.comp hi_cont hginv_maps).div (hd_cont.comp hi_cont hginv_maps)
      (fun y hy => ne_of_gt (hg_deriv _ (hginv_maps y hy)))
  have hq_pos : ∀ y ∈ Set.Ioo 0 Rmax, 0 < pushDensity p g ginv y := by
    intro y hy
    exact div_pos (hp_pos _ (hginv_maps y hy)) (hg_deriv _ (hginv_maps y hy))
  have hjac : ∀ s ∈ I, pushDensity p g ginv (g s) = p s / deriv g s := by
    intro s hs
    simp only [pushDensity, hginv_left s hs]
  have himage : g '' I = Set.Ioo 0 Rmax := by
    apply Set.Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      exact hg_maps s hs
    · intro y hy
      exact hg_surj y hy
  have hd : ∀ s ∈ I, HasDerivWithinAt g (deriv g s) I s := by
    intro s hs
    exact ((hg_diff.differentiableOn (by norm_num) s hs).differentiableAt
      (hI_open.mem_nhds hs)).hasDerivAt.hasDerivWithinAt
  have hweight : ∀ s ∈ I, |deriv g s| • pushDensity p g ginv (g s) = p s := by
    intro s hs
    rw [smul_eq_mul, abs_of_pos (hg_deriv s hs), hjac s hs,
      mul_div_cancel₀ _ (ne_of_gt (hg_deriv s hs))]
  have hq_int : IntegrableOn (pushDensity p g ginv) (Set.Ioo 0 Rmax) := by
    rw [← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul
      hI_meas hd hg_mono.injOn]
    exact (integrableOn_congr_fun hweight hI_meas).mpr hp_int
  have hq_prob : ∫ y in Set.Ioo 0 Rmax, pushDensity p g ginv y = 1 := by
    rw [← himage, integral_image_eq_integral_abs_deriv_smul
      hI_meas hd hg_mono.injOn]
    exact (setIntegral_congr_fun hI_meas hweight).trans hp_prob
  have hmap : Measure.map g (stimulusMeasure p I) =
      responseMeasure p g ginv Rmax := by
    have hgm : AEMeasurable g (stimulusMeasure p I) :=
      (hg_diff.continuousOn.aemeasurable hI_meas).mono_ac
        (withDensity_absolutelyContinuous _ _)
    apply Measure.ext_of_lintegral
    intro φ hφ
    have hφg : AEMeasurable (fun s => φ (g s)) (volume.restrict I) :=
      hφ.comp_aemeasurable (hg_diff.continuousOn.aemeasurable hI_meas)
    rw [lintegral_map' hφ.aemeasurable hgm, stimulusMeasure,
      lintegral_withDensity_eq_lintegral_mul₀ hp_int.aemeasurable.ennreal_ofReal
        hφg,
      responseMeasure,
      lintegral_withDensity_eq_lintegral_mul₀ hq_int.aemeasurable.ennreal_ofReal
        hφ.aemeasurable]
    change (∫⁻ s in I, ENNReal.ofReal (p s) * φ (g s)) =
      ∫⁻ y in Set.Ioo 0 Rmax, ENNReal.ofReal (pushDensity p g ginv y) * φ y
    rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul
      hI_meas hd hg_mono.injOn]
    apply setLIntegral_congr_fun hI_meas
    intro s hs
    dsimp only
    rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
    simpa only [smul_eq_mul] using congrArg (fun x => ENNReal.ofReal x * φ (g s))
      (hweight s hs).symm
  have hiff : (∀ y ∈ Set.Ioo 0 Rmax, pushDensity p g ginv y = 1 / Rmax) ↔
      ∀ s ∈ I, g s = Rmax * cdf p I s := by
    constructor
    · intro hu s hs
      have hS : MeasurableSet (Set.Iic s ∩ I) := measurableSet_Iic.inter hI_meas
      have hleft : g '' (Set.Iic s ∩ I) = Set.Ioc 0 (g s) := by
        apply Set.Subset.antisymm
        · rintro _ ⟨t, ⟨hts, htI⟩, rfl⟩
          exact ⟨(hg_maps t htI).1, hg_mono.monotoneOn htI hs hts⟩
        · intro y hy
          obtain ⟨t, ht, hty⟩ := hg_surj y ⟨hy.1, hy.2.trans_lt (hg_maps s hs).2⟩
          exact ⟨t, ⟨(hg_mono.le_iff_le ht hs).mp (hty ▸ hy.2), ht⟩, hty⟩
      have he : (∫ y in Set.Ioc 0 (g s), pushDensity p g ginv y) = cdf p I s := by
        rw [← hleft, integral_image_eq_integral_abs_deriv_smul hS
          (fun t ht => (hd t ht.2).mono Set.inter_subset_right)
          (hg_mono.injOn.mono Set.inter_subset_right)]
        exact setIntegral_congr_fun hS (fun t ht => hweight t ht.2)
      have hec : (∫ y in Set.Ioc 0 (g s), pushDensity p g ginv y) = g s / Rmax := by
        rw [setIntegral_congr_fun measurableSet_Ioc
          (fun y hy => hu y ⟨hy.1, hy.2.trans_lt (hg_maps s hs).2⟩), integral_const]
        simp only [Measure.restrict_apply_univ, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal (hg_maps s hs).1.le, smul_eq_mul, mul_one_div]
      have hz := (eq_div_iff (ne_of_gt hR)).mp (he.symm.trans hec)
      simpa only [mul_comm] using hz.symm
    · intro he y hy
      have hder : deriv g (ginv y) = Rmax * p (ginv y) := by
        apply HasDerivAt.deriv
        apply ((cdf_hasDerivAt I hI_open p hp_cont hp_int (ginv y)
          (hginv_maps y hy)).const_mul Rmax).congr_of_eventuallyEq
        filter_upwards [hI_open.mem_nhds (hginv_maps y hy)] with s hs
        exact he s hs
      rw [pushDensity, hder]
      apply (div_eq_iff (mul_pos hR (hp_pos _ (hginv_maps y hy))).ne').mpr
      rw [one_div, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hR), one_mul]
  have hent := entropy_bound_uniform (pushDensity p g ginv) Rmax hR_image
    hq_cont hq_pos hq_int hq_prob
  refine ⟨hq_cont, hq_pos, hjac, hq_int, hq_prob, hmap, hent.1, hent.2.trans hiff, ?_⟩
  intro he
  have hu := hiff.mpr he
  refine ⟨hu, hmap.trans ?_⟩
  unfold responseMeasure uniformMeasure
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [hu y hy]

end WantedExt.Biology.LaughlinHistogramEqualizationWanted
