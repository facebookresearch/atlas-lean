/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.KermackMcKendrickDoseThreshold
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponential-decay regression for the dose-threshold epidemic model

The exponential-decay instance checks the susceptible formula, accumulated dose,
first-reaching onset, finite cumulative and susceptible limits, and reproduction
number. Constant-force instances cross a fixed positive resistance and apply both
Volterra specializations, including the exponential resistance density. Their
initial-infective cumulative forces are continuous and nondecreasing.

Source: Joan Ponce and Horst R. Thieme, "A Kermack–McKendrick type epidemic model with double
threshold phenomenon (and a possible application to Covid-19)", Journal of Mathematical
Biology 92 (2026), 33, https://doi.org/10.1007/s00285-026-02348-8;
numbering as in arXiv:2409.17278, Sections 2 and 4, especially (2.3), (2.12)–(2.23),
(4.6) and (4.13); extended-limit notation is (1.5)–(1.7), and the reproduction number is
(3.4) and (4.15).
-/

namespace DomainsTest.Biology.Epidemiology.KermackMcKendrickDoseThreshold

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open WantedExt.Biology.KermackMcKendrickDoseThresholdWanted

private noncomputable def testI : ℝ → ℝ := fun t => Real.exp (-t)

private noncomputable def testJ : ℝ → ℝ := fun t => 1 - Real.exp (-t)

private noncomputable def testS : ℝ → ℝ := fun t => 2 * Real.exp (-(1 - Real.exp (-t)))

private noncomputable def testP : ℝ → ℝ := fun a => Real.exp (-a)

private def testK : ℝ → ℝ := fun _ => 1

private noncomputable def testSigma : ℝ → ℝ := fun m => Real.exp (-m)

private noncomputable def testNu : Measure ℝ :=
  (volume.restrict (Ici 0)).withDensity (fun m => ENNReal.ofReal (testSigma m))

private theorem testS0 : testS 0 = 2 := by
  change (2:ℝ) * Real.exp (-(1 - Real.exp (-0))) = 2
  simp

private theorem testJ0 : testJ 0 = 0 := by
  change (1:ℝ) - Real.exp (-0) = 0
  simp

private theorem testJle1 : ∀ s, testJ s ≤ 1 := by
  intro s
  change (1:ℝ) - Real.exp (-s) ≤ 1
  linarith [Real.exp_nonneg (-s)]

private theorem testRR0 :
    ∀ y, y ≤ 2 → resistanceResponse (Measure.dirac 2) y = 0 := by
  classical
  intro y hy
  simp only [resistanceResponse]
  rw [setIntegral_dirac, ite_eq_left (mem_Ici.mpr (by norm_num : (0:ℝ) ≤ 2))]
  have hmax : max (y - 2) 0 = 0 := max_eq_right (sub_nonpos.mpr hy)
  rw [hmax]
  change doseResponse 0 = 0
  simp [doseResponse]

private theorem testRestrictEq :
    volume.restrict (Ici (0:ℝ)) = volume.restrict (Ioi (0:ℝ)) := by
  have hne0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    have h : {x : ℝ | x ≠ 0} ∈ ae volume := by
      rw [mem_ae_iff]
      apply measure_mono_null (t := {(0:ℝ)}) _ Real.volume_singleton
      intro x hx
      simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hx
      simp [hx]
    exact h
  have hae : Ici (0:ℝ) =ᵐ[volume] Ioi (0:ℝ) := by
    filter_upwards [hne0] with x hx
    simp only [mem_Ici, mem_Ioi]
    exact ⟨fun h => lt_of_le_of_ne' h hx, le_of_lt⟩
  exact Measure.restrict_congr_set hae

private theorem testSigmaInt : IntegrableOn testSigma (Ici 0) := by
  change Integrable _ (volume.restrict (Ici 0))
  rw [testRestrictEq]
  exact integrableOn_exp_neg_Ioi 0

private theorem testSigmaVal : (∫ m in Ici 0, testSigma m) = 1 := by
  have h : (∫ m in Ici 0, testSigma m) = ∫ m in Ioi 0, testSigma m := by
    rw [testRestrictEq]
  rw [h]
  have hval := integral_exp_neg_Ioi (0:ℝ)
  simpa [testSigma] using hval

private theorem testPKeq : (fun a => testP a * testK a) = testSigma := by
  funext a
  simp [testP, testK, testSigma]

example :
    testS 1 = 2 * Real.exp (-(1 - Real.exp (-1))) ∧
    (∫ s in (0:ℝ)..1, Real.exp (-s)) = 1 - Real.exp (-1) ∧
    BecomesInfectiveAt testI 0 (1/2) (Real.log 2) ∧
    cumulativeLimit testJ = 1 ∧
    Tendsto (fun t => ENNReal.ofReal (testJ t)) atTop (𝓝 1) ∧
    Tendsto testS atTop (𝓝 (2 * Real.exp (-1))) ∧
    resistanceResponse (Measure.dirac 2) 3 = 1 - Real.exp (-1) ∧
    (testJ 1 = (∫ a in (0:ℝ)..1, 2 * doseResponse (max (testJ (1 - a) - 2) 0) *
      testP a * testK a) + testJ 1) ∧
    IsDistributedResistance testNu testSigma ∧
    basicReproductionNumber 2 testP testK = ENNReal.ofReal 2 ∧
    doseResponse 0 = 0 ∧
    finalSusceptibles 2 ⊤ = 0 := by
  have hνsupport : Measure.dirac (2:ℝ) (Set.Iio 0) = 0 := by
    rw [Measure.dirac_apply]
    exact Set.indicator_of_notMem (by norm_num) 1
  have hS₀ : 0 ≤ testS 0 := by
    rw [testS0]
    norm_num
  have hScont : ContinuousOn testS (Ici 0) := by
    have h : Continuous fun t : ℝ => 2 * Real.exp (-(1 - Real.exp (-t))) := by
      continuity
    exact h.continuousOn
  have hSderiv : ∀ t, 0 < t → HasDerivAt testS (-(testS t * testI t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) t := (hasDerivAt_id t).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-t) * -1) t :=
      h1.exp
    have h3 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t))
        (0 - Real.exp (-t) * -1) t := (hasDerivAt_const t (1:ℝ)).sub h2
    have h4 : HasDerivAt (fun t : ℝ => -(1 - Real.exp (-t)))
        (-(0 - Real.exp (-t) * -1)) t := h3.neg
    have h5 : HasDerivAt (fun t : ℝ => Real.exp (-(1 - Real.exp (-t))))
        (Real.exp (-(1 - Real.exp (-t))) * (-(0 - Real.exp (-t) * -1))) t :=
      h4.exp
    have h6 : HasDerivAt (fun t : ℝ => 2 * Real.exp (-(1 - Real.exp (-t))))
        (2 * (Real.exp (-(1 - Real.exp (-t))) * (-(0 - Real.exp (-t) * -1))))
        t := h5.const_mul 2
    have hval : 2 * (Real.exp (-(1 - Real.exp (-t))) *
        (-(0 - Real.exp (-t) * -1))) = -(testS t * testI t) := by
      simp only [testS, testI]
      ring
    rw [hval] at h6
    exact h6
  have hI : ∀ t, 0 ≤ t → 0 ≤ testI t := by
    intro t _
    change 0 ≤ Real.exp (-t)
    exact Real.exp_nonneg _
  have hcont_exp : Continuous fun x : ℝ => Real.exp (-x) := by continuity
  have hIint : ∀ t, 0 ≤ t → IntervalIntegrable testI volume 0 t := by
    intro t _
    exact hcont_exp.intervalIntegrable 0 t
  have hJ : ∀ t, 0 ≤ t → testJ t = ∫ s in 0..t, testI s := by
    intro t ht
    have hderiv : ∀ x ∈ uIcc 0 t,
        HasDerivAt (fun x => -Real.exp (-x)) (Real.exp (-x)) x := by
      rw [uIcc_of_le ht]
      intro x hx
      have h1 : HasDerivAt (fun x : ℝ => -x) (-1) x := (hasDerivAt_id x).neg
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-x) * -1)
          x := h1.exp
      have h3 : HasDerivAt (fun x : ℝ => -Real.exp (-x))
          (-(Real.exp (-x) * -1)) x := h2.neg
      have heq : -(Real.exp (-x) * -1) = Real.exp (-x) := by ring
      rw [heq] at h3
      exact h3
    have hint : IntervalIntegrable (fun x => Real.exp (-x)) volume 0 t :=
      hcont_exp.intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hftc2 : (∫ y in 0..t, Real.exp (-y)) =
        -Real.exp (-t) - -Real.exp (-0) := hftc
    have hexp0 : Real.exp (-(0:ℝ)) = 1 := by simp
    rw [hexp0] at hftc2
    have hval : (∫ y in 0..t, Real.exp (-y)) = 1 - Real.exp (-t) := by
      linarith [hftc2]
    change 1 - Real.exp (-t) = ∫ s in 0..t, Real.exp (-s)
    exact hval.symm
  have hP : ∀ a, 0 ≤ a → 0 ≤ testP a ∧ testP a ≤ 1 := by
    intro a ha
    change 0 ≤ Real.exp (-a) ∧ Real.exp (-a) ≤ 1
    exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)⟩
  have hPmono : AntitoneOn testP (Ici 0) := by
    intro x hx y hy hxy
    change Real.exp (-y) ≤ Real.exp (-x)
    exact Real.exp_le_exp.mpr (neg_le_neg hxy)
  have hP₀ : testP 0 = 1 := by
    change Real.exp (-0) = 1
    simp
  have hκmeas : AEStronglyMeasurable testK (volume.restrict (Ici 0)) :=
    aestronglyMeasurable_const
  have hκnonneg : ∀ᵐ a ∂volume.restrict (Ici 0), 0 ≤ testK a :=
    Eventually.of_forall fun _ => zero_le_one
  have hκbounded : eLpNormEssSup testK (volume.restrict (Ici 0)) < ⊤ :=
    eLpNormEssSup_lt_top_of_ae_bound
      (Eventually.of_forall fun a => (by simp [testK] : ‖testK a‖ ≤ 1))
  have hJ₀cont : ContinuousOn testJ (Ici 0) := by
    have h : Continuous fun t : ℝ => 1 - Real.exp (-t) := by continuity
    exact h.continuousOn
  have hJ₀mono : MonotoneOn testJ (Ici 0) := by
    intro x hx y hy hxy
    change 1 - Real.exp (-x) ≤ 1 - Real.exp (-y)
    have h := Real.exp_le_exp.mpr (neg_le_neg hxy)
    linarith [h]
  have hJ₀zero : testJ 0 = 0 := testJ0
  have hνint : ∀ y, 0 ≤ y →
      IntegrableOn (fun m => doseResponse (max (y - m) 0)) (Ici 0)
        (Measure.dirac 2) := by
    intro y _
    have hrest : (Measure.dirac (2:ℝ)).restrict (Ici 0) = Measure.dirac 2 :=
      Measure.restrict_eq_self_of_ae_mem
        ((ae_dirac_iff measurableSet_Ici).mpr
          (mem_Ici.mpr (by norm_num : (0:ℝ) ≤ 2)))
    change Integrable _ ((Measure.dirac 2).restrict (Ici 0))
    rw [hrest]
    exact integrable_dirac eNorm_lt_top
  have hvolterraInt : ∀ t, 0 ≤ t → IntervalIntegrable
      (fun a => testS 0 * resistanceResponse (Measure.dirac 2) (testJ (t - a)) *
        testP a * testK a) volume 0 t := by
    intro t ht
    have hfun : (fun a => testS 0 *
          resistanceResponse (Measure.dirac 2) (testJ (t - a)) * testP a *
          testK a) = fun _ => (0:ℝ) := by
      funext a
      have h0 : resistanceResponse (Measure.dirac 2) (testJ (t - a)) = 0 :=
        testRR0 _ (le_trans (testJle1 _) one_le_two)
      simp [h0]
    rw [hfun]
    exact intervalIntegrable_const
  have hvolterra : ∀ t, 0 ≤ t → testJ t = (∫ a in 0..t, testS 0 *
      resistanceResponse (Measure.dirac 2) (testJ (t - a)) * testP a * testK a) +
      testJ t := by
    intro t ht
    have hint : (∫ a in 0..t, testS 0 *
        resistanceResponse (Measure.dirac 2) (testJ (t - a)) * testP a *
        testK a) = 0 := by
      have hfun : (fun a => testS 0 *
          resistanceResponse (Measure.dirac 2) (testJ (t - a)) * testP a *
          testK a) = fun _ => (0:ℝ) := by
        funext a
        have h0 : resistanceResponse (Measure.dirac 2) (testJ (t - a)) = 0 :=
          testRR0 _ (le_trans (testJle1 _) one_le_two)
        simp [h0]
      rw [hfun]
      simp
    rw [hint, zero_add]
  have main := dose_threshold_epidemic testS testI testJ testJ testP testK
    (Measure.dirac 2) hνsupport hS₀ hScont hSderiv hI hIint hJ hP hPmono hP₀
    hκmeas hκnonneg hκbounded hJ₀cont hJ₀mono hJ₀zero hνint hvolterraInt hvolterra
  obtain ⟨hS, hdose, honset, hlimJ0, hlimJ, hSlim, hfixed, _, hR0⟩ := main
  have eLim : cumulativeLimit testJ = 1 := by
    have h1 : Tendsto (fun t : ℝ => 1 - Real.exp (-t)) atTop (𝓝 1) := by
      have h : Tendsto (fun t : ℝ => 1 - Real.exp (-t)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero
      simpa using h
    have h2 : Tendsto (fun t : ℝ => ENNReal.ofReal (1 - Real.exp (-t))) atTop
        (𝓝 (ENNReal.ofReal 1)) := (ENNReal.continuous_ofReal.tendsto _).comp h1
    rw [ENNReal.ofReal_one] at h2
    have h3 : Tendsto (fun t => ENNReal.ofReal (testJ t)) atTop (𝓝 1) := h2
    exact tendsto_nhds_unique hlimJ0 h3
  have eDistProp : IsDistributedResistance testNu testSigma := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h : Continuous fun m : ℝ => Real.exp (-m) :=
        Real.continuous_exp.comp continuous_neg
      exact h.continuousOn
    · intro m _
      change (0:ℝ) ≤ Real.exp (-m)
      exact Real.exp_nonneg _
    · exact testSigmaInt
    · exact testSigmaVal
    · rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hS 1 zero_le_one
    rw [testS0] at h
    have hJ1 : testJ 1 = 1 - Real.exp (-1) := rfl
    rw [hJ1] at h
    have hS1 : testS 1 = 2 * Real.exp (-(1 - Real.exp (-1))) := rfl
    rw [hS1] at h ⊢
  · have h := hdose 0 1 le_rfl zero_le_one
    have hJ1 : testJ 1 = 1 - Real.exp (-1) := rfl
    rw [hJ1, testJ0, sub_zero] at h
    have hI : (fun s => testI s) = (fun s => Real.exp (-s)) := rfl
    rw [hI] at h
    exact h
  · rw [honset 0 (1/2) (Real.log 2)]
    refine ⟨le_rfl, by norm_num, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2),
      ?_, ?_⟩
    · have h2 : Real.exp (-Real.log 2) = 1/2 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
        norm_num
      have hJlog : testJ (Real.log 2) = 1/2 := by
        change (1:ℝ) - Real.exp (-Real.log 2) = 1/2
        rw [h2]
        norm_num
      have hJ0 : testJ 0 = 0 := testJ0
      rw [hJlog, hJ0, sub_zero]
    · intro u hu
      rw [mem_Ico] at hu
      have hJ0 : testJ (0:ℝ) = 0 := testJ0
      have hu2 : (1:ℝ)/2 < Real.exp (-u) := by
        have hlt : -Real.log 2 < -u := neg_lt_neg hu.2
        have h := Real.exp_lt_exp.mpr hlt
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)] at h
        have h2inv : ((2:ℝ))⁻¹ = 1/2 := by norm_num
        rw [h2inv] at h
        exact h
      rw [hJ0, sub_zero]
      change 1 - Real.exp (-u) < 1/2
      linarith [hu2]
  · exact eLim
  · rw [← eLim]
    exact hlimJ
  · have hfin : finalSusceptibles 2 1 = 2 * Real.exp (-1) := by
      have h1r : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      rw [h1r]
      unfold finalSusceptibles
      rw [ite_eq_right ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal zero_le_one]
    rw [testS0, eLim, hfin] at hSlim
    exact hSlim
  · classical
    simp only [resistanceResponse]
    rw [setIntegral_dirac, ite_eq_left (mem_Ici.mpr (by norm_num : (0:ℝ) ≤ 2))]
    have hmax : max ((3:ℝ) - 2) 0 = 1 := by
      rw [(by norm_num : (3:ℝ) - 2 = 1), max_eq_left (by norm_num : (0:ℝ) ≤ 1)]
    rw [hmax]
    change doseResponse 1 = 1 - Real.exp (-1)
    simp [doseResponse]
  · have h := hfixed 2 ⟨by norm_num, rfl⟩ 1 zero_le_one
    rwa [testS0] at h
  · exact eDistProp
  · have hPk : IntegrableOn (fun a => testP a * testK a) (Ici 0) := by
      rw [testPKeq]
      exact testSigmaInt
    have h := hR0 hPk
    rw [testS0] at h
    have hval : (∫ a in Ici 0, testP a * testK a) = 1 := by
      rw [testPKeq]
      exact testSigmaVal
    rw [hval, mul_one] at h
    exact h
  · simp [doseResponse]
  · unfold finalSusceptibles
    rw [ite_eq_left rfl]

private theorem response_bounds (y m : ℝ) :
    0 ≤ doseResponse (max (y - m) 0) ∧ doseResponse (max (y - m) 0) ≤ 1 := by
  constructor
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _)))
  · exact sub_le_self _ (Real.exp_nonneg _)

private theorem response_continuous (m : ℝ) :
    Continuous (fun y => doseResponse (max (y - m) 0)) := by
  unfold doseResponse
  continuity

private theorem resistance_integrable (ν : Measure ℝ) [IsProbabilityMeasure ν] (y : ℝ) :
    IntegrableOn (fun m => doseResponse (max (y - m) 0)) (Ici 0) ν := by
  apply (integrable_const (1 : ℝ)).mono'
  · have h : Continuous (fun m => doseResponse (max (y - m) 0)) := by
      unfold doseResponse
      continuity
    exact h.aestronglyMeasurable
  · exact Eventually.of_forall fun m => by
      rw [Real.norm_eq_abs, abs_of_nonneg (response_bounds y m).1]
      exact (response_bounds y m).2

private theorem resistance_continuous (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Continuous (resistanceResponse ν) := by
  apply continuous_of_dominated (bound := fun _ => (1 : ℝ))
  · intro y
    exact (resistance_integrable ν y).aestronglyMeasurable
  · intro y
    exact Eventually.of_forall fun m => by
      rw [Real.norm_eq_abs, abs_of_nonneg (response_bounds y m).1]
      exact (response_bounds y m).2
  · exact integrable_const _
  · exact Eventually.of_forall response_continuous

private theorem resistance_bounds (ν : Measure ℝ) [IsProbabilityMeasure ν] (y : ℝ) :
    0 ≤ resistanceResponse ν y ∧ resistanceResponse ν y ≤ 1 := by
  constructor
  · exact integral_nonneg fun m => (response_bounds y m).1
  · have h := integral_mono (resistance_integrable ν y) (integrable_const (1 : ℝ))
      (fun m => (response_bounds y m).2)
    have hmass : (∫ _m in Ici 0, (1 : ℝ) ∂ν) = ν.real (Ici 0) := by
      simp [measureReal_def]
    rw [hmass] at h
    exact h.trans measureReal_le_one

private noncomputable def rampJ0 (ν : Measure ℝ) (t : ℝ) : ℝ :=
  t - ∫ s in 0..t, (1 / 2 : ℝ) * resistanceResponse ν s

private theorem ramp_specializations (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsupport : ν (Iio 0) = 0) :
    (∀ m, IsFixedResistance ν m → ∀ t, 0 ≤ t →
      t = (∫ a in 0..t, doseResponse (max (t - a - m) 0) * (1 / 2 : ℝ)) +
        rampJ0 ν t) ∧
    (∀ σ, IsDistributedResistance ν σ → ∀ t, 0 ≤ t →
      t = (∫ a in 0..t,
        (∫ m in Ici 0, doseResponse (max (t - a - m) 0) * σ m) * (1 / 2 : ℝ)) +
        rampJ0 ν t) ∧
    Tendsto (fun t => ENNReal.ofReal (rampJ0 ν t)) atTop
      (𝓝 (cumulativeLimit (rampJ0 ν))) ∧
    Tendsto (fun t : ℝ => ENNReal.ofReal t) atTop (𝓝 (cumulativeLimit id)) ∧
    Tendsto (fun t : ℝ => Real.exp (-t)) atTop
      (𝓝 (finalSusceptibles 1 (cumulativeLimit id))) := by
  have hR := resistance_continuous ν
  have hf : Continuous (fun s => (1 / 2 : ℝ) * resistanceResponse ν s) :=
    continuous_const.mul hR
  have hder : ∀ t, HasDerivAt (rampJ0 ν) (1 - (1 / 2 : ℝ) * resistanceResponse ν t) t := by
    intro t
    exact (hasDerivAt_id t).sub (intervalIntegral.integral_hasDerivAt_right
      (hf.intervalIntegrable 0 t) (hf.stronglyMeasurableAtFilter volume (𝓝 t))
      hf.continuousAt)
  have hcont : ContinuousOn (rampJ0 ν) (Ici 0) :=
    fun t _ => (hder t).continuousAt.continuousWithinAt
  have hmono : MonotoneOn (rampJ0 ν) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
    · exact fun t _ => (hder t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hder t).deriv]
      linarith [(resistance_bounds ν t).2]
  have hSder : ∀ t, 0 < t → HasDerivAt (fun t : ℝ => Real.exp (-t))
      (-(Real.exp (-t) * 1)) t := by
    intro t _
    simpa using ((hasDerivAt_id t).neg.exp)
  have hVint : ∀ t, 0 ≤ t → IntervalIntegrable
      (fun a => Real.exp (-0) * resistanceResponse ν (t - a) * 1 * (1 / 2 : ℝ))
      volume 0 t := by
    intro t _
    have h : Continuous (fun a => Real.exp (-0) * resistanceResponse ν (t - a) *
        1 * (1 / 2 : ℝ)) := by
      exact ((continuous_const.mul (hR.comp (continuous_const.sub continuous_id))).mul
        continuous_const).mul continuous_const
    exact h.intervalIntegrable _ _
  have hV : ∀ t, 0 ≤ t → t = (∫ a in 0..t,
      Real.exp (-0) * resistanceResponse ν (t - a) * 1 * (1 / 2 : ℝ)) + rampJ0 ν t := by
    intro t _
    have heq : (fun a => Real.exp (-0) * resistanceResponse ν (t - a) * 1 * (1 / 2 : ℝ)) =
        fun a => (1 / 2 : ℝ) * resistanceResponse ν (t - a) := by
      funext a
      simp only [neg_zero, Real.exp_zero, one_mul, mul_one]
      exact mul_comm _ _
    rw [heq, intervalIntegral.integral_comp_sub_left
      (fun s => (1 / 2 : ℝ) * resistanceResponse ν s) t, sub_self, sub_zero, rampJ0]
    ring
  have main := dose_threshold_epidemic (fun t => Real.exp (-t)) (fun _ => 1)
    id (rampJ0 ν) (fun _ => 1) (fun _ => (1 / 2 : ℝ)) ν hsupport
    (by simp) (by fun_prop) hSder (fun _ _ => zero_le_one)
    (fun _ _ => intervalIntegrable_const) (by intro t _; simp)
    (by intro a _; exact ⟨zero_le_one, le_rfl⟩)
    (by intro a _ b _ _; exact le_rfl) rfl aestronglyMeasurable_const
    (Eventually.of_forall (by intro a; norm_num))
    (eLpNormEssSup_lt_top_of_ae_bound (Eventually.of_forall
      (fun _ => (by norm_num : ‖(1 / 2 : ℝ)‖ ≤ 1)))) hcont hmono
    (by simp [rampJ0]) (fun y _ => resistance_integrable ν y) hVint hV
  obtain ⟨_, _, _, hlimJ0, hlimJ, hSlim, hfixed, hdist, _⟩ := main
  refine ⟨?_, ?_, hlimJ0, hlimJ, ?_⟩
  · intro m hm t ht
    simpa using hfixed m hm t ht
  · intro σ hσ t ht
    simpa using hdist σ hσ t ht
  · simpa using hSlim

example : cumulativeLimit id = ⊤ ∧
    Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) := by
  have htop : cumulativeLimit id = ⊤ := by
    simpa [cumulativeLimit] using
      (ENNReal.iSup_coe_eq_top (f := id)).mpr
        (by simpa only [range_id] using (not_bddAbove_univ : ¬BddAbove (univ : Set ℝ≥0)))
  have hs : Measure.dirac (1 : ℝ) (Iio 0) = 0 := by simp
  obtain ⟨_, _, _, _, hSlim⟩ := ramp_specializations (Measure.dirac 1) hs
  exact ⟨htop, by simpa [htop, finalSusceptibles] using hSlim⟩

example :
    (2 : ℝ) = (∫ a in 0..2, doseResponse (max (2 - a - 1) 0) * (1 / 2 : ℝ)) +
      rampJ0 (Measure.dirac 1) 2 ∧
    (∀ a ∈ Ioo (0 : ℝ) 1, 0 < doseResponse (max (2 - a - 1) 0) * (1 / 2 : ℝ)) := by
  have hs : Measure.dirac (1 : ℝ) (Iio 0) = 0 := by simp
  constructor
  · exact (ramp_specializations (Measure.dirac 1) hs).1 1 ⟨zero_lt_one, rfl⟩ 2 (by norm_num)
  · intro a ha
    have hpos : 0 < 2 - a - 1 := by linarith [ha.2]
    apply mul_pos _ (by norm_num)
    rw [max_eq_left hpos.le]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hpos))

private theorem testDistributed : IsDistributedResistance testNu testSigma := by
  refine ⟨?_, ?_, testSigmaInt, testSigmaVal, rfl⟩
  · exact (Real.continuous_exp.comp continuous_neg).continuousOn
  · exact fun m _ => (Real.exp_pos (-m)).le

private theorem testNu_probability : IsProbabilityMeasure testNu := by
  constructor
  change ((volume.restrict (Ici 0)).withDensity
    (fun m => ENNReal.ofReal (testSigma m))) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_restrict
    MeasurableSet.univ, univ_inter]
  rw [← ofReal_integral_eq_lintegral_ofReal testSigmaInt
    (Eventually.of_forall fun m => (Real.exp_pos (-m)).le), testSigmaVal,
    ENNReal.ofReal_one]

private theorem testNu_support : testNu (Iio 0) = 0 := by
  apply (withDensity_absolutelyContinuous _ _)
  rw [Measure.restrict_apply measurableSet_Iio]
  have h : Iio (0 : ℝ) ∩ Ici 0 = ∅ := by
    ext m
    simp only [mem_inter_iff, mem_Iio, mem_Ici, mem_empty_iff_false, iff_false]
    exact fun hm => (not_lt_of_ge hm.2) hm.1
  rw [h, measure_empty]

example :
    (2 : ℝ) = (∫ a in 0..2,
      (∫ m in Ici 0, doseResponse (max (2 - a - m) 0) * testSigma m) * (1 / 2 : ℝ)) +
      rampJ0 testNu 2 ∧
    (∀ a ∈ Ioo (0 : ℝ) 1, ∀ m ∈ Ioo (0 : ℝ) 1,
      0 < doseResponse (max (2 - a - m) 0) * testSigma m * (1 / 2 : ℝ)) := by
  let _ := testNu_probability
  constructor
  · exact (ramp_specializations testNu testNu_support).2.1 testSigma testDistributed 2 (by norm_num)
  · intro a ha m hm
    have hpos : 0 < 2 - a - m := by linarith [ha.2, hm.2]
    apply mul_pos _ (by norm_num)
    apply mul_pos _ (Real.exp_pos _)
    rw [max_eq_left hpos.le]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hpos))

end DomainsTest.Biology.Epidemiology.KermackMcKendrickDoseThreshold
