/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.KermackMcKendrickDoseThreshold
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponential-decay regression for the dose-threshold epidemic model

A concrete instance with exponentially decaying force of infection, nontrivial
susceptibles, fixed resistance at `m = 2`, and an exponential resistance density
exercises all nine conclusions: the susceptible formula, the accumulated-dose
identity, first-reaching infective onset at `log 2` for resistance `1 / 2`, the
finite extended limits, the susceptible limit `2 / e`, the fixed-resistance
Volterra equation, the distributed-resistance inner identity, and the
reproduction number `2`.

Source: Joan Ponce and Horst R. Thieme, "A Kermack–McKendrick type epidemic model with double
threshold phenomenon (and a possible application to Covid-19)", Journal of Mathematical
Biology 92 (2026), 33, https://doi.org/10.1007/s00285-026-02348-8;
numbering as in arXiv:2409.17278, Sections 2 and 4, especially (2.3), (2.12)–(2.23),
(4.6) and (4.13); extended-limit notation is (1.5)–(1.7), and the reproduction number is
(3.4) and (4.15).
-/

namespace DomainsTest.Biology.KermackMcKendrickDoseThreshold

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
    (∀ y, 0 ≤ y → resistanceResponse testNu y =
      ∫ m in Ici 0, doseResponse (max (y - m) 0) * testSigma m) ∧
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro y _
    obtain ⟨hcont, hnn, _, _, _⟩ := eDistProp
    have haemeas : AEMeasurable (fun m => ENNReal.ofReal (testSigma m))
        ((volume.restrict (Ici 0)).restrict (Ici 0)) := by
      rw [Measure.restrict_restrict measurableSet_Ici, inter_self]
      exact (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
        (hcont.aestronglyMeasurable measurableSet_Ici)).aemeasurable
    have htop : ∀ᵐ x ∂((volume.restrict (Ici 0)).restrict (Ici 0)),
        (fun m => ENNReal.ofReal (testSigma m)) x < ⊤ :=
      Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
    have hwd := setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      (μ := volume.restrict (Ici 0)) (s := Ici 0)
      (f := fun m => ENNReal.ofReal (testSigma m)) haemeas htop
      (fun m => doseResponse (max (y - m) 0)) measurableSet_Ici
    have hbase : (∫ m in Ici 0, (ENNReal.ofReal (testSigma m)).toReal •
          doseResponse (max (y - m) 0) ∂(volume.restrict (Ici 0))) =
        ∫ m in Ici 0, (ENNReal.ofReal (testSigma m)).toReal •
          doseResponse (max (y - m) 0) ∂volume := by
      rw [Measure.restrict_restrict measurableSet_Ici, inter_self]
    have hmeas : (∫ m in Ici 0, (ENNReal.ofReal (testSigma m)).toReal •
          doseResponse (max (y - m) 0) ∂(volume.restrict (Ici 0))) =
        ∫ m in Ici 0, doseResponse (max (y - m) 0) * testSigma m ∂volume := by
      rw [hbase]
      apply setIntegral_congr_ae measurableSet_Ici
      apply Eventually.of_forall
      intro m hm
      rw [ENNReal.toReal_ofReal (hnn m hm), smul_eq_mul]
      exact mul_comm _ _
    simp only [resistanceResponse, testNu]
    rw [hwd]
    exact hmeas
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

end DomainsTest.Biology.KermackMcKendrickDoseThreshold
