/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import MathlibExt.Probability.CdfContinuityPoints

/-!
# Exit-age distribution of a steady flow

For a steady single-inlet, single-outlet flow, the finite nonzero outlet-flow measure is
normalized to the sampling probability `P`, and the exit-age law `μ` is the pushforward of
`P` along the almost everywhere nonnegative travel-time map `T`. This module proves
`MathlibExt.Chemistry.exitAgeDistribution_steadyFlow`: `P` and `μ` are probability measures,
`T` has law `μ`, the cdf is the pushforward cdf, `μ` charges only nonnegative times, an
ordinary density integrates to one and gives the cdf by integration over initial segments, a
fixed transit time gives a Dirac mass with a unit cdf jump and no ordinary density, and an
ideal pulse test recovers the normalized outlet response with complete recovery.

Source: H. S. Fogler, *Elements of Chemical Reaction Engineering*, 5th ed., Chapter 16,
§16.2.1 (pulse response) and §16.4.1 (ideal plug flow),
https://websites.umich.edu/~elements/5e/16chap/Fogler_Web_Ch16.pdf.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MathlibExt.Chemistry

/-- **Exit-age distribution of a steady flow.** In a steady, conservative single-inlet,
single-outlet flow with eventual exit, `outletFlow` measures material elements by their
contribution to the outlet flow. Normalizing this finite, nonzero measure gives the sampling
probability `P`; it is not uniform sampling of the material inside the vessel. The measurable,
almost everywhere nonnegative, real-valued `T` records the elapsed time from entry to exit.
Thus eventual exit is represented by finite travel times, and its law `μ` is a probability
measure with CDF `F t = P.real {ω | T ω ≤ t}`.

An ordinary density `E` means that `μ` is Lebesgue measure on nonnegative times weighted by
`ENNReal.ofReal ∘ E`, with `E` nonnegative almost everywhere and integrable. Then
`F t = ∫ s in Icc 0 t, E s` for `t ≥ 0`, and `∫ s in Ici 0, E s = 1`. A fixed transit time
`τ ≥ 0` gives `Measure.dirac τ`, whose CDF includes a unit jump at `τ`, and has no ordinary
Lebesgue density. The atom is the CDF jump, as in
`MathlibExt.Probability.CdfContinuityPoints.measure_singleton_eq_cdf_sub_leftLim`.

For a conservative ideal pulse test, `q > 0` is the constant outlet volumetric flow and
`M > 0` is the injected tracer amount. Representative tracer transport and complete recovery
are expressed by `hresponse`: the measure of tracer amount passing the outlet, with density
`q * c`, equals `M • μ`. The response `c` is nonnegative almost everywhere, integrable, and has
positive integral. Its normalized representative `E t = c t / ∫ s in Ici 0, c s` represents
`μ`, integrates to one, and gives its CDF; complete recovery gives `q * ∫ s in Ici 0, c s = M`.
Density representatives are identified almost everywhere. Normalization uses total tracer
passing the outlet, rather than peak concentration.

Source: H. S. Fogler, *Elements of Chemical Reaction Engineering*, 5th ed., Chapter 16,
§16.2.1 (pulse response) and §16.4.1 (ideal plug flow),
https://websites.umich.edu/~elements/5e/16chap/Fogler_Web_Ch16.pdf. -/
public theorem exitAgeDistribution_steadyFlow
    {Ω : Type*} [MeasurableSpace Ω]
    (outletFlow : Measure Ω) [IsFiniteMeasure outletFlow] [NeZero outletFlow]
    (T : Ω → ℝ) (hT : AEMeasurable T outletFlow)
    (hT_nonneg : ∀ᵐ ω ∂outletFlow, 0 ≤ T ω) :
    let P := (outletFlow univ)⁻¹ • outletFlow
    let μ := P.map T
    let F : ℝ → ℝ := cdf μ
    let ν : Measure ℝ := volume.restrict (Ici 0)
    IsProbabilityMeasure P ∧ IsProbabilityMeasure μ ∧ HasLaw T μ P ∧
    (∀ t : ℝ, F t = P.real {ω | T ω ≤ t}) ∧ μ (Iio 0) = 0 ∧
    (∀ (E : ℝ → ℝ)
      (_hE_nonneg : ∀ᵐ t ∂ν, 0 ≤ E t)
      (_hE_int : Integrable E ν)
      (_hE_law : μ = ν.withDensity (fun t => ENNReal.ofReal (E t))),
      HasPDF T P volume ∧ (∫ t in Ici 0, E t) = 1 ∧
        ∀ t : ℝ, 0 ≤ t → F t = ∫ s in Icc 0 t, E s) ∧
    (∀ (τ : ℝ) (_hτ : 0 ≤ τ) (_hfixed : T =ᵐ[P] fun _ => τ),
      μ = Measure.dirac τ ∧ ¬ HasPDF T P volume ∧
        (∀ t : ℝ, F t = if t < τ then 0 else 1) ∧
        ENNReal.ofReal (F τ - Function.leftLim F τ) = 1) ∧
    ∀ (c : ℝ → ℝ) (q M : ℝ) (_hq : 0 < q) (_hM : 0 < M)
      (_hc_nonneg : ∀ᵐ t ∂ν, 0 ≤ c t)
      (_hc_int : Integrable c ν)
      (_hc_pos : 0 < ∫ t in Ici 0, c t)
      (_hresponse : ν.withDensity (fun t => ENNReal.ofReal (q * c t)) =
        ENNReal.ofReal M • μ),
      let E : ℝ → ℝ := fun t => c t / ∫ s in Ici 0, c s
      q * (∫ t in Ici 0, c t) = M ∧
      μ = ν.withDensity (fun t => ENNReal.ofReal (E t)) ∧
      HasPDF T P volume ∧ (∀ᵐ t ∂ν, 0 ≤ E t) ∧ Integrable E ν ∧
      (∫ t in Ici 0, E t) = 1 ∧
      (∀ t : ℝ, 0 ≤ t → F t = ∫ s in Icc 0 t, E s) ∧
      pdf T P ν =ᵐ[ν] fun t => ENNReal.ofReal (E t)
    := by
  intro P μ F ν
  have hProbP : IsProbabilityMeasure P := by
    change IsProbabilityMeasure ((outletFlow univ)⁻¹ • outletFlow)
    infer_instance
  have hT_P : AEMeasurable T P := hT.smul_measure ((outletFlow univ)⁻¹)
  have hProbμ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (P.map T)
    infer_instance
  have hProb_map : IsProbabilityMeasure (P.map T) := hProbμ
  have hP_nonneg : ∀ᵐ ω ∂P, 0 ≤ T ω :=
    Measure.ae_smul_measure hT_nonneg ((outletFlow univ)⁻¹)
  have hHasLaw : HasLaw T μ P := hasLaw_map hT_P
  have hF_eq : ∀ t : ℝ, F t = P.real {ω | T ω ≤ t} := by
    intro t
    have h1 : F t = μ.real (Iic t) := cdf_eq_real μ t
    have h2 : μ.real (Iic t) = P.real (T ⁻¹' (Iic t)) :=
      map_measureReal_apply_of_aemeasurable hT_P measurableSet_Iic
    exact h1.trans h2
  have hμ_Iio : μ (Iio 0) = 0 := by
    have hmem : ∀ᵐ ω ∂P, ω ∉ T ⁻¹' (Iio 0) := by
      filter_upwards [hP_nonneg] with ω h0 hcon
      simp only [Set.mem_preimage, Set.mem_Iio] at hcon
      linarith
    have hnull : (T ⁻¹' (Iio 0))ᶜ ∈ ae P := hmem
    have h0 : P (T ⁻¹' (Iio 0)) = 0 := by
      have h := mem_ae_iff.mp hnull
      rwa [compl_compl] at h
    have hmap : μ (Iio 0) = P (T ⁻¹' (Iio 0)) :=
      Measure.map_apply_of_aemeasurable hT_P measurableSet_Iio
    exact hmap.trans h0
  have hDensity : ∀ (E : ℝ → ℝ), (∀ᵐ t ∂ν, 0 ≤ E t) → Integrable E ν →
      μ = ν.withDensity (fun t => ENNReal.ofReal (E t)) →
      HasPDF T P volume ∧ (∫ t in Ici 0, E t) = 1 ∧
        ∀ t : ℝ, 0 ≤ t → F t = ∫ s in Icc 0 t, E s := by
    intro E hE_nonneg hE_int hE_law
    have hAC : Measure.AbsolutelyContinuous (P.map T) volume := by
      have h1 : Measure.AbsolutelyContinuous μ ν := by
        rw [hE_law]
        exact withDensity_absolutelyContinuous ν _
      have hle : ν ≤ volume := Measure.restrict_le_self
      have h2 : Measure.AbsolutelyContinuous ν volume := hle.absolutelyContinuous
      exact h1.trans h2
    have hHasPDF : HasPDF T P volume := hasPDF_iff.mpr ⟨hT_P, inferInstance, hAC⟩
    have hInt1 : (∫ t in Ici 0, E t) = 1 := by
      have hμ1 : μ univ = 1 := measure_univ
      have hoR : ENNReal.ofReal (∫ t, E t ∂ν) = μ univ := by
        rw [hE_law, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        exact ofReal_integral_eq_lintegral_ofReal hE_int hE_nonneg
      rw [hμ1, ← ENNReal.ofReal_one] at hoR
      have hnn : 0 ≤ ∫ t, E t ∂ν := integral_nonneg_of_ae hE_nonneg
      have h2 : (∫ t, E t ∂ν) = 1 :=
        (ENNReal.ofReal_eq_ofReal_iff hnn zero_le_one).mp hoR
      exact h2
    have hCDF : ∀ t : ℝ, 0 ≤ t → F t = ∫ s in Icc 0 t, E s := by
      intro t _ht
      have hFt : F t = (μ (Iic t)).toReal := cdf_eq_real μ t
      have hsub : Icc 0 t ⊆ Ici 0 := Set.Icc_subset_Ici_self
      have hInt_sub : Integrable E (volume.restrict (Icc 0 t)) := by
        have h := hE_int.restrict (s := Icc 0 t)
        rwa [Measure.restrict_restrict_of_subset hsub] at h
      have hnonneg_sub : ∀ᵐ s ∂(volume.restrict (Icc 0 t)), 0 ≤ E s :=
        ae_restrict_of_ae_restrict_of_subset hsub hE_nonneg
      have hinter : Iic t ∩ Ici (0 : ℝ) = Icc 0 t := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc]
        exact and_comm
      have hμIic : μ (Iic t) = ∫⁻ s in Icc 0 t, ENNReal.ofReal (E s) ∂volume := by
        rw [hE_law, withDensity_apply _ measurableSet_Iic]
        change ∫⁻ a, ENNReal.ofReal (E a) ∂((volume.restrict (Ici 0)).restrict (Iic t)) =
          ∫⁻ s in Icc 0 t, ENNReal.ofReal (E s) ∂volume
        rw [Measure.restrict_restrict measurableSet_Iic, hinter]
      have hIntEq : (∫⁻ s in Icc 0 t, ENNReal.ofReal (E s) ∂volume).toReal
          = ∫ s in Icc 0 t, E s :=
        (integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict (Icc 0 t))
          hnonneg_sub hInt_sub.aestronglyMeasurable).symm
      rw [hFt, hμIic]
      exact hIntEq
    exact ⟨hHasPDF, hInt1, hCDF⟩
  refine ⟨hProbP, hProbμ, hHasLaw, hF_eq, hμ_Iio, hDensity, ?_, ?_⟩
  · intro τ _hτ hfixed
    have hmap : P.map T = Measure.dirac τ := by
      have h1 : P.map T = P.map (fun _ => τ) := Measure.map_congr hfixed
      rw [h1, Measure.map_const, measure_univ, one_smul]
    have hμd : μ = Measure.dirac τ := hmap
    have hnoPDF : ¬ HasPDF T P volume := by
      intro hPDF
      have hPDFinst := hPDF
      have hAC : Measure.AbsolutelyContinuous (P.map T) volume :=
        HasPDF.absolutelyContinuous
      rw [hmap] at hAC
      have hvol : volume ({τ} : Set ℝ) = 0 := Real.volume_singleton
      have h0 := hAC hvol
      rw [Measure.dirac_apply_of_mem (Set.mem_singleton τ)] at h0
      exact one_ne_zero h0
    have hFdirac : ∀ t : ℝ, F t = if t < τ then 0 else 1 := by
      intro t
      have hFt : F t = (μ (Iic t)).toReal := cdf_eq_real μ t
      rw [hμd] at hFt
      by_cases h : t < τ
      · rw [ite_eq_left h]
        have hmem : τ ∉ Iic t := by
          intro hm
          exact absurd (Set.mem_Iic.mp hm) (not_le_of_gt h)
        rw [hFt, Measure.dirac_apply _ _, Set.indicator_of_notMem hmem _,
          ENNReal.toReal_zero]
      · rw [ite_eq_right h]
        have hmem : τ ∈ Iic t := Set.mem_Iic.mpr (le_of_not_gt h)
        rw [hFt, Measure.dirac_apply_of_mem hmem, ENNReal.toReal_one]
    have hjump : ENNReal.ofReal (F τ - Function.leftLim F τ) = 1 := by
      have h :=
        MathlibExt.Probability.CdfContinuityPoints.measure_singleton_eq_cdf_sub_leftLim
          μ τ
      have hdirac : μ {τ} = 1 := by
        rw [hμd]
        exact Measure.dirac_apply_of_mem (Set.mem_singleton τ)
      rw [hdirac] at h
      exact h.symm
    exact ⟨hμd, hnoPDF, hFdirac, hjump⟩
  · intro c q M hq hM hc_nonneg hc_int hc_pos hresponse E
    have hq0 : q ≠ 0 := ne_of_gt hq
    have hI0 : (∫ t in Ici 0, c t) ≠ 0 := ne_of_gt hc_pos
    have hqc_int : Integrable (fun t => q * c t) ν := hc_int.const_mul q
    have hqc_nonneg : ∀ᵐ t ∂ν, 0 ≤ q * c t :=
      hc_nonneg.mono fun t ht => mul_nonneg hq.le ht
    have hqM : q * (∫ t in Ici 0, c t) = M := by
      have h1 : ν.withDensity (fun t => ENNReal.ofReal (q * c t)) univ
          = (ENNReal.ofReal M • μ) univ := by rw [hresponse]
      rw [withDensity_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul, measure_univ,
        mul_one, setLIntegral_univ] at h1
      have h2 : ENNReal.ofReal (∫ t, q * c t ∂ν)
          = ∫⁻ a, ENNReal.ofReal (q * c a) ∂ν :=
        ofReal_integral_eq_lintegral_ofReal hqc_int hqc_nonneg
      have h3 : (∫ t, q * c t ∂ν) = q * ∫ t, c t ∂ν := integral_const_mul q c
      have h4 : ENNReal.ofReal (q * ∫ t, c t ∂ν) = ENNReal.ofReal M := by
        rw [← h3]
        exact h2.trans h1
      have hnn : 0 ≤ q * ∫ t, c t ∂ν := mul_nonneg hq.le hc_pos.le
      have h5 : q * ∫ t, c t ∂ν = M :=
        (ENNReal.ofReal_eq_ofReal_iff hnn hM.le).mp h4
      exact h5
    have hE_law : μ = ν.withDensity (fun t => ENNReal.ofReal (E t)) := by
      have hcM0 : ENNReal.ofReal M ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hM
      have hcMtop : ENNReal.ofReal M ≠ ∞ := ENNReal.ofReal_ne_top
      have hMinv : (ENNReal.ofReal M)⁻¹ ≠ ∞ := by
        rw [← ENNReal.ofReal_inv_of_pos hM]
        exact ENNReal.ofReal_ne_top
      have hμ : μ = (ENNReal.ofReal M)⁻¹
          • ν.withDensity (fun t => ENNReal.ofReal (q * c t)) := by
        have h := congrArg (fun m => (ENNReal.ofReal M)⁻¹ • m) hresponse
        rw [← smul_assoc, smul_eq_mul, ENNReal.inv_mul_cancel hcM0 hcMtop,
          one_smul] at h
        exact h.symm
      rw [hμ, ← withDensity_smul' _ _ hMinv]
      apply withDensity_congr_ae
      filter_upwards with t
      rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_inv_of_pos hM,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hM.le)]
      congr 1
      change M⁻¹ * (q * c t) = c t / ∫ s in Ici 0, c s
      rw [← hqM]
      have hqI0 : q * ∫ s in Ici 0, c s ≠ 0 := mul_ne_zero hq0 hI0
      field_simp
    have hE_nonneg : ∀ᵐ t ∂ν, 0 ≤ E t := by
      filter_upwards [hc_nonneg] with t ht
      change 0 ≤ c t / ∫ s in Ici 0, c s
      exact div_nonneg ht hc_pos.le
    have hE_int : Integrable E ν := hc_int.div_const (∫ s in Ici 0, c s)
    obtain ⟨hHasPDF_E, hIntE, hCDF_E⟩ := hDensity E hE_nonneg hE_int hE_law
    have hpdf : pdf T P ν =ᵐ[ν] fun t => ENNReal.ofReal (E t) := by
      have hfm : AEMeasurable (fun t => ENNReal.ofReal (E t)) ν :=
        ENNReal.measurable_ofReal.comp_aemeasurable hE_int.aemeasurable
      have hmapν : P.map T = ν.withDensity (fun t => ENNReal.ofReal (E t)) := hE_law
      have hPDFν : HasPDF T P ν :=
        hasPDF_of_map_eq_withDensity hT_P _ hfm hmapν
      exact (pdf.eq_of_map_eq_withDensity _ hfm).mp hmapν
    exact ⟨hqM, hE_law, hHasPDF_E, hE_nonneg, hE_int, hIntE, hCDF_E, hpdf⟩

end MathlibExt.Chemistry
