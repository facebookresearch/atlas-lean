/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Kinetics.ExitAgeDistribution
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for the exit-age distribution of a steady flow

A fixed transit time of two time units with outlet-flow mass two gives a Dirac exit-age law:
the tests check the outlet-flow mass, the law, the absence of an ordinary density, the cdf
below, at and above the transit time, and the unit cdf jump. A uniform-type exit-age law on
`Icc 1 2` with outlet-flow mass two exercises the density case: the tests check the
outlet-flow mass, the sampling law has a density, the density integrates to one, the cdf at
the interior time three-halves is one-half, the cdf vanishes before the support and is one
at time two, and the law charges only nonnegative times. An ideal pulse test with response
`c1`, flow `3` and amount `6` checks complete recovery, the normalized integral and the pdf
identity.

Source: H. S. Fogler, *Elements of Chemical Reaction Engineering*, 5th ed., Chapter 16,
§16.2.1 (pulse response) and §16.4.1 (ideal plug flow),
https://websites.umich.edu/~elements/5e/16chap/Fogler_Web_Ch16.pdf.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MathlibExtTest.Chemistry.ExitAgeDistribution

/-! ## Fixed transit time -/

/-- Outlet-flow measure for the fixed-transit test: twice `Measure.dirac 0`. -/
private noncomputable abbrev outletFlowA : Measure ℝ :=
  (2 : ℝ≥0∞) • Measure.dirac (0:ℝ)

/-- The fixed-transit outlet-flow mass is two, so normalization is nontrivial. -/
private theorem houtletA_univ : outletFlowA univ = 2 := by
  show (((2 : ℝ≥0∞) • Measure.dirac (0:ℝ)) : Measure ℝ) univ = 2
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ 0), mul_one]

/-- The fixed-transit outlet-flow measure is finite. -/
private instance hfinA : IsFiniteMeasure outletFlowA := by
  constructor
  rw [houtletA_univ]
  simp

/-- The fixed-transit outlet-flow measure is nonzero. -/
private instance hneA : NeZero outletFlowA := by
  constructor
  intro h0
  have h := houtletA_univ
  rw [h0] at h
  simp at h

/-- Sampling probability for the fixed-transit test: normalized `outletFlowA`. -/
private noncomputable abbrev PtestA : Measure ℝ :=
  (outletFlowA univ)⁻¹ • outletFlowA

/-- Exit-age law for the fixed-transit test: pushforward along the constant time `2`. -/
private noncomputable abbrev μtestA : Measure ℝ := PtestA.map (fun _ => (2:ℝ))

/-- CDF for the fixed-transit test. -/
private noncomputable abbrev FtestA : ℝ → ℝ := cdf μtestA

/-- Full conclusions for the fixed-transit instance. -/
private theorem hthA :
    let P := (outletFlowA univ)⁻¹ • outletFlowA
    let μ := P.map (fun _ => (2:ℝ))
    let F : ℝ → ℝ := cdf μ
    let ν : Measure ℝ := volume.restrict (Ici 0)
    IsProbabilityMeasure P ∧ IsProbabilityMeasure μ ∧
    HasLaw (fun _ => (2:ℝ)) μ P ∧
    (∀ t : ℝ, F t = P.real {ω | (fun _ => (2:ℝ)) ω ≤ t}) ∧ μ (Iio 0) = 0 ∧
    (∀ (E : ℝ → ℝ)
      (_hE_nonneg : ∀ᵐ t ∂ν, 0 ≤ E t)
      (_hE_int : Integrable E ν)
      (_hE_law : μ = ν.withDensity (fun t => ENNReal.ofReal (E t))),
      HasPDF (fun _ => (2:ℝ)) P volume ∧ (∫ t in Ici 0, E t) = 1 ∧
        ∀ t : ℝ, 0 ≤ t → F t = ∫ s in Icc 0 t, E s) ∧
    (∀ (τ : ℝ) (_hτ : 0 ≤ τ) (_hfixed : (fun _ => (2:ℝ)) =ᵐ[P] fun _ => τ),
      μ = Measure.dirac τ ∧ ¬ HasPDF (fun _ => (2:ℝ)) P volume ∧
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
      HasPDF (fun _ => (2:ℝ)) P volume ∧ (∀ᵐ t ∂ν, 0 ≤ E t) ∧ Integrable E ν ∧
      (∫ t in Ici 0, E t) = 1 ∧
      (∀ t : ℝ, 0 ≤ t → F t = ∫ s in Icc 0 t, E s) ∧
      pdf (fun _ => (2:ℝ)) P ν =ᵐ[ν] fun t => ENNReal.ofReal (E t) :=
  MathlibExt.Chemistry.exitAgeDistribution_steadyFlow outletFlowA
    (fun _ => (2:ℝ)) measurable_const.aemeasurable
    (ae_of_all _ fun _ => show (0:ℝ) ≤ 2 by norm_num)

/-- Basic conclusions for the fixed-transit instance. -/
private theorem hBaseA : IsProbabilityMeasure PtestA ∧ IsProbabilityMeasure μtestA ∧
    HasLaw (fun _ => (2:ℝ)) μtestA PtestA ∧
    (FtestA 1 = PtestA.real {ω | (fun _ => (2:ℝ)) ω ≤ 1}) ∧
    μtestA (Iio 0) = 0 :=
  ⟨hthA.1, hthA.2.1, hthA.2.2.1, hthA.2.2.2.1 1, hthA.2.2.2.2.1⟩

/-- Fixed-transit conclusions for the transit time `2`. -/
private theorem hFixA : μtestA = Measure.dirac 2 ∧
    ¬ HasPDF (fun _ => (2:ℝ)) PtestA volume ∧
    (∀ t : ℝ, FtestA t = if t < 2 then 0 else 1) ∧
    ENNReal.ofReal (FtestA 2 - Function.leftLim FtestA 2) = 1 :=
  hthA.2.2.2.2.2.2.1 2 (by norm_num) Filter.EventuallyEq.rfl

/-- The fixed-transit outlet flow has mass two. -/
private theorem testA_mass : outletFlowA univ = 2 := houtletA_univ

/-- The normalized Dirac sampling probability is a probability measure. -/
private theorem testA_prob_P : IsProbabilityMeasure PtestA := hBaseA.1

/-- The fixed-transit exit-age law is a probability measure. -/
private theorem testA_prob_μ : IsProbabilityMeasure μtestA := hBaseA.2.1

/-- The constant travel time has the Dirac exit-age law. -/
private theorem testA_hasLaw : HasLaw (fun _ => (2:ℝ)) μtestA PtestA := hBaseA.2.2.1

/-- The cdf is the pushforward cdf on the fixed-transit instance. -/
private theorem testA_cdf_eq : FtestA 1 = PtestA.real {ω | (fun _ => (2:ℝ)) ω ≤ 1} :=
  hBaseA.2.2.2.1

/-- The fixed-transit law charges only nonnegative times. -/
private theorem testA_support : μtestA (Iio 0) = 0 := hBaseA.2.2.2.2

/-- A fixed transit time of two gives the Dirac mass at two. -/
private theorem testA_law : μtestA = Measure.dirac 2 := hFixA.1

/-- A fixed transit time has no ordinary Lebesgue density. -/
private theorem testA_noPDF : ¬ HasPDF (fun _ => (2:ℝ)) PtestA volume := hFixA.2.1

/-- The Dirac cdf vanishes strictly before the transit time. -/
private theorem testA_cdf_below : FtestA 1 = 0 := by
  have h := hFixA.2.2.1 (1:ℝ)
  rwa [ite_eq_left (show (1:ℝ) < 2 by norm_num)] at h

/-- The Dirac cdf equals one at the transit time. -/
private theorem testA_cdf_at : FtestA 2 = 1 := by
  have h := hFixA.2.2.1 (2:ℝ)
  rwa [ite_eq_right (show ¬ (2:ℝ) < 2 by norm_num)] at h

/-- The Dirac cdf equals one strictly after the transit time. -/
private theorem testA_cdf_above : FtestA 3 = 1 := by
  have h := hFixA.2.2.1 (3:ℝ)
  rwa [ite_eq_right (show ¬ (3:ℝ) < 2 by norm_num)] at h

/-- The cdf jump at the transit time is a unit atom. -/
private theorem testA_jump : ENNReal.ofReal (FtestA 2 - Function.leftLim FtestA 2) = 1 :=
  hFixA.2.2.2

/-! ## Uniform-type density on `Icc 1 2` -/

/-- Exit-age density for the continuous test: the indicator of `Icc 1 2`. -/
private noncomputable abbrev E0 : ℝ → ℝ := Set.indicator (Icc (1:ℝ) 2) (fun _ => 1)

/-- Extended-nonnegative density matching `E0`. -/
private noncomputable abbrev g0 : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (E0 t)

/-- Lebesgue measure restricted to nonnegative times. -/
private noncomputable abbrev nutest : Measure ℝ := volume.restrict (Ici 0)

/-- Outlet-flow measure for the continuous test. -/
private noncomputable abbrev outletFlowTest : Measure ℝ := nutest.withDensity g0

/-- Scaled extended-nonnegative density with total mass two. -/
private noncomputable abbrev g2 : ℝ → ℝ≥0∞ := (2 : ℝ≥0∞) • g0

/-- Scaled outlet-flow measure for the continuous test, of mass two. -/
private noncomputable abbrev outletFlowTest2 : Measure ℝ := nutest.withDensity g2

/-- Sampling probability for the continuous test. -/
private noncomputable abbrev Ptest : Measure ℝ :=
  (outletFlowTest2 univ)⁻¹ • outletFlowTest2

/-- Exit-age law for the continuous test: pushforward along the identity. -/
private noncomputable abbrev mutest : Measure ℝ := Ptest.map id

/-- CDF for the continuous test. -/
private noncomputable abbrev Ftest : ℝ → ℝ := cdf mutest

/-- The volume of `Icc 1 2` is one. -/
private theorem hvol12 : volume (Icc (1:ℝ) 2) = 1 := by
  have h2 : (2:ℝ) - 1 = 1 := by norm_num
  rw [Real.volume_Icc, h2, ENNReal.ofReal_one]

/-- `Icc 1 2` lies in the nonnegative half-line. -/
private theorem hsub0 : Icc (1:ℝ) 2 ⊆ Ici (0:ℝ) :=
  fun x hx => le_trans (by norm_num) hx.1

/-- The extended density is the indicator of `Icc 1 2`. -/
private theorem hg_eq : g0 = (Icc (1:ℝ) 2).indicator 1 := by
  funext t
  show ENNReal.ofReal (Set.indicator (Icc (1:ℝ) 2) (fun _ => (1:ℝ)) t)
    = (Icc (1:ℝ) 2).indicator 1 t
  by_cases ht : t ∈ Icc (1:ℝ) 2
  · rw [Set.indicator_of_mem ht (fun _ => (1:ℝ)),
      Set.indicator_of_mem ht (1 : ℝ → ℝ≥0∞)]
    simp only [ENNReal.ofReal_one, Pi.one_apply]
  · rw [Set.indicator_of_notMem ht (fun _ => (1:ℝ)),
      Set.indicator_of_notMem ht (1 : ℝ → ℝ≥0∞), ENNReal.ofReal_zero]

/-- The outlet-flow mass is the integral of the density. -/
private theorem hwithDensity_univ : outletFlowTest univ = ∫⁻ a, g0 a ∂nutest := by
  show (nutest.withDensity g0) univ = ∫⁻ a, g0 a ∂nutest
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]

/-- The outlet-flow measure is already normalized. -/
private theorem huniv : outletFlowTest univ = 1 := by
  rw [hwithDensity_univ, hg_eq, lintegral_indicator measurableSet_Icc]
  simp only [Pi.one_apply]
  show ∫⁻ a, (1:ℝ≥0∞) ∂((volume.restrict (Ici 0)).restrict (Icc (1:ℝ) 2)) = 1
  rw [Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_self_of_subset_left hsub0, lintegral_one,
    Measure.restrict_apply_univ]
  exact hvol12

/-- The density integrates to one against `nutest`. -/
private theorem hlint1 : ∫⁻ a, g0 a ∂nutest = 1 := hwithDensity_univ.symm.trans huniv

/-- The outlet-flow measure is finite. -/
private instance hfin : IsFiniteMeasure outletFlowTest := by
  apply isFiniteMeasure_withDensity
  rw [hlint1]
  exact ENNReal.one_ne_top

/-- The outlet-flow measure is a probability measure. -/
private instance hprob_test : IsProbabilityMeasure outletFlowTest := ⟨huniv⟩

/-- The scaled outlet-flow measure is twice the unscaled one. -/
private theorem hwith2 : outletFlowTest2 = (2 : ℝ≥0∞) • outletFlowTest := by
  show nutest.withDensity ((2 : ℝ≥0∞) • g0) = (2 : ℝ≥0∞) • nutest.withDensity g0
  rw [withDensity_smul' _ _ (by simp : (2 : ℝ≥0∞) ≠ ∞)]

/-- The scaled outlet-flow mass is two, so normalization is nontrivial. -/
private theorem huniv2 : outletFlowTest2 univ = 2 := by
  rw [hwith2, smul_apply, smul_eq_mul, huniv, mul_one]

/-- The scaled outlet-flow measure is finite. -/
private instance hfin2 : IsFiniteMeasure outletFlowTest2 := by
  constructor
  rw [huniv2]
  simp

/-- The scaled outlet-flow measure is nonzero. -/
private instance hne2 : NeZero outletFlowTest2 := by
  constructor
  intro h0
  have h := huniv2
  rw [h0] at h
  simp at h

/-- The density is measurable. -/
private theorem hmeas_E0 : Measurable E0 :=
  measurable_const.indicator measurableSet_Icc

/-- The extended density is measurable. -/
private theorem hmeas_g0 : Measurable g0 :=
  ENNReal.measurable_ofReal.comp hmeas_E0

/-- Travel times are almost everywhere nonnegative. -/
private theorem hnonneg : ∀ᵐ ω ∂outletFlowTest, 0 ≤ id ω := by
  rw [show outletFlowTest = nutest.withDensity g0 from rfl,
    ae_withDensity_iff hmeas_g0]
  refine ae_of_all _ fun t ht => ?_
  have ht' : ENNReal.ofReal (E0 t) ≠ 0 := ht
  have hpos : 0 < E0 t := ENNReal.ofReal_ne_zero_iff.mp ht'
  have hmem : t ∈ Icc (1:ℝ) 2 := by
    by_contra hcon
    have h0 : E0 t = 0 := Set.indicator_of_notMem hcon (fun _ => (1:ℝ))
    linarith
  show (0:ℝ) ≤ t
  exact le_trans (by norm_num) hmem.1

/-- Travel times are almost everywhere nonnegative for the scaled outlet flow. -/
private theorem hnonneg2 : ∀ᵐ ω ∂outletFlowTest2, 0 ≤ id ω := by
  rw [hwith2]
  exact Measure.ae_smul_measure hnonneg (2 : ℝ≥0∞)

/-- The sampling probability equals the unscaled outlet-flow measure. -/
private theorem hP_eq : Ptest = outletFlowTest := by
  show (outletFlowTest2 univ)⁻¹ • outletFlowTest2 = outletFlowTest
  rw [huniv2, hwith2, ← smul_assoc, smul_eq_mul,
    ENNReal.inv_mul_cancel (by simp : (2 : ℝ≥0∞) ≠ 0)
      (by simp : (2 : ℝ≥0∞) ≠ ∞),
    one_smul]

/-- The exit-age law equals the outlet-flow measure. -/
private theorem hμ_eq : mutest = outletFlowTest := by
  show Ptest.map id = outletFlowTest
  rw [hP_eq, Measure.map_id]

/-- The exit-age law is the density law of `E0`. -/
private theorem hE0_law : mutest = nutest.withDensity (fun t => ENNReal.ofReal (E0 t)) :=
  hμ_eq.trans rfl

/-- The density is almost everywhere nonnegative. -/
private theorem hE0_nonneg : ∀ᵐ t ∂nutest, 0 ≤ E0 t := by
  refine ae_of_all _ fun t => ?_
  by_cases ht : t ∈ Icc (1:ℝ) 2
  · have h1 : E0 t = 1 := Set.indicator_of_mem ht (fun _ => (1:ℝ))
    rw [h1]
    exact zero_le_one
  · have h0 : E0 t = 0 := Set.indicator_of_notMem ht (fun _ => (1:ℝ))
    rw [h0]

/-- The density is integrable. -/
private theorem hE0_int : Integrable E0 nutest := by
  rw [show E0 = Set.indicator (Icc (1:ℝ) 2) (fun _ => (1:ℝ)) from rfl,
    integrable_indicator_iff measurableSet_Icc]
  refine integrableOn_const ?_
  have hrr : nutest.restrict (Icc (1:ℝ) 2) = volume.restrict (Icc (1:ℝ) 2) :=
    Measure.restrict_restrict_of_subset hsub0
  have h2 : (nutest.restrict (Icc (1:ℝ) 2)) univ = 1 := by
    rw [hrr, Measure.restrict_apply_univ]
    exact hvol12
  rw [Measure.restrict_apply_univ] at h2
  rw [h2]
  exact ENNReal.one_ne_top

/-- The density integrates to one over `Icc 0 2`. -/
private theorem hE0_int_02 : (∫ s in Icc (0:ℝ) 2, E0 s) = 1 := by
  have hsub : Icc (1:ℝ) 2 ⊆ Icc (0:ℝ) 2 :=
    fun x hx => ⟨le_trans (by norm_num) hx.1, hx.2⟩
  show ∫ s, E0 s ∂(volume.restrict (Icc (0:ℝ) 2)) = 1
  show ∫ s, Set.indicator (Icc (1:ℝ) 2) (fun _ => (1:ℝ)) s
    ∂(volume.restrict (Icc (0:ℝ) 2)) = 1
  rw [integral_indicator measurableSet_Icc]
  show ∫ s, (fun _ => (1:ℝ)) s
    ∂((volume.restrict (Icc (0:ℝ) 2)).restrict (Icc (1:ℝ) 2)) = 1
  rw [Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_self_of_subset_left hsub]
  show ∫ s in Icc (1:ℝ) 2, (1:ℝ) ∂volume = 1
  rw [setIntegral_const, measureReal_def, hvol12, ENNReal.toReal_one, one_smul]

/-- The density integrates to one-half over `Icc 0 (3/2)`. -/
private theorem hE0_int_03half : (∫ s in Icc (0:ℝ) (3/2), E0 s) = 1/2 := by
  have hinter : Icc (1:ℝ) 2 ∩ Icc (0:ℝ) (3/2) = Icc (1:ℝ) (3/2) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · rintro ⟨⟨hx1, _⟩, _, hx32⟩
      exact ⟨hx1, hx32⟩
    · rintro ⟨hx1, hx32⟩
      exact ⟨⟨hx1, le_trans hx32 (by norm_num)⟩, le_trans (by norm_num) hx1, hx32⟩
  show ∫ s, E0 s ∂(volume.restrict (Icc (0:ℝ) (3/2))) = 1/2
  show ∫ s, Set.indicator (Icc (1:ℝ) 2) (fun _ => (1:ℝ)) s
    ∂(volume.restrict (Icc (0:ℝ) (3/2))) = 1/2
  rw [integral_indicator measurableSet_Icc]
  show ∫ s, (fun _ => (1:ℝ)) s
    ∂((volume.restrict (Icc (0:ℝ) (3/2))).restrict (Icc (1:ℝ) 2)) = 1/2
  rw [Measure.restrict_restrict measurableSet_Icc, hinter]
  show ∫ s in Icc (1:ℝ) (3/2), (1:ℝ) ∂volume = 1/2
  rw [setIntegral_const, measureReal_def]
  have hvol : volume (Icc (1:ℝ) (3/2)) = ENNReal.ofReal (1/2) := by
    have h2 : (3/2:ℝ) - 1 = 1/2 := by norm_num
    rw [Real.volume_Icc, h2]
  rw [hvol, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2), smul_eq_mul, mul_one]

/-- The density integrates to zero over `Icc 0 (1/2)`. -/
private theorem hE0_int_0half : (∫ s in Icc (0:ℝ) (1/2), E0 s) = 0 := by
  apply setIntegral_eq_zero_of_ae_eq_zero
  refine ae_of_all _ fun t ht => ?_
  have hcon : t ∉ Icc (1:ℝ) 2 := by
    intro hm
    linarith [ht.2, hm.1]
  exact Set.indicator_of_notMem hcon (fun _ => (1:ℝ))

/-- Full conclusions for the continuous instance. -/
private theorem hthB :
    let P := (outletFlowTest2 univ)⁻¹ • outletFlowTest2
    let μ := P.map id
    let F : ℝ → ℝ := cdf μ
    let ν : Measure ℝ := volume.restrict (Ici 0)
    IsProbabilityMeasure P ∧ IsProbabilityMeasure μ ∧ HasLaw id μ P ∧
    (∀ t : ℝ, F t = P.real {ω | id ω ≤ t}) ∧ μ (Iio 0) = 0 ∧
    (∀ (E : ℝ → ℝ)
      (_hE_nonneg : ∀ᵐ t ∂ν, 0 ≤ E t)
      (_hE_int : Integrable E ν)
      (_hE_law : μ = ν.withDensity (fun t => ENNReal.ofReal (E t))),
      HasPDF id P volume ∧ (∫ t in Ici 0, E t) = 1 ∧
        ∀ t : ℝ, 0 ≤ t → F t = ∫ s in Icc 0 t, E s) ∧
    (∀ (τ : ℝ) (_hτ : 0 ≤ τ) (_hfixed : id =ᵐ[P] fun _ => τ),
      μ = Measure.dirac τ ∧ ¬ HasPDF id P volume ∧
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
      HasPDF id P volume ∧ (∀ᵐ t ∂ν, 0 ≤ E t) ∧ Integrable E ν ∧
      (∫ t in Ici 0, E t) = 1 ∧
      (∀ t : ℝ, 0 ≤ t → F t = ∫ s in Icc 0 t, E s) ∧
      pdf id P ν =ᵐ[ν] fun t => ENNReal.ofReal (E t) :=
  MathlibExt.Chemistry.exitAgeDistribution_steadyFlow outletFlowTest2 id
    aemeasurable_id hnonneg2

/-- Density conclusions for the indicator density `E0`. -/
private theorem hDensB : HasPDF id Ptest volume ∧ (∫ t in Ici 0, E0 t) = 1 ∧
    ∀ t : ℝ, 0 ≤ t → Ftest t = ∫ s in Icc 0 t, E0 s :=
  hthB.2.2.2.2.2.1 E0 hE0_nonneg hE0_int hE0_law

/-- The continuous exit-age law charges only nonnegative times. -/
private theorem hSuppB : mutest (Iio 0) = 0 :=
  hthB.2.2.2.2.1

/-- The scaled outlet flow has mass two. -/
private theorem testB_mass : outletFlowTest2 univ = 2 := huniv2

/-- The uniform-type law has an ordinary Lebesgue density. -/
private theorem testB_hasPDF : HasPDF id Ptest volume := hDensB.1

/-- The indicator density integrates to one. -/
private theorem testB_integral : (∫ t in Ici 0, E0 t) = 1 := hDensB.2.1

/-- The cdf at time two is one. -/
private theorem testB_cdf_two : Ftest 2 = 1 := by
  have h := hDensB.2.2 2 (by norm_num)
  rwa [hE0_int_02] at h

/-- The cdf at the interior time three-halves is one-half. -/
private theorem testB_cdf_mid : Ftest (3/2) = 1/2 := by
  have h := hDensB.2.2 (3/2) (by norm_num)
  rwa [hE0_int_03half] at h

/-- The cdf vanishes before the support. -/
private theorem testB_cdf_before : Ftest (1/2) = 0 := by
  have h := hDensB.2.2 (1/2) (by norm_num)
  rwa [hE0_int_0half] at h

/-- The continuous law charges only nonnegative times. -/
private theorem testB_support : mutest (Iio 0) = 0 := hSuppB

/-! ## Ideal pulse test -/

/-- Pulse-test response: twice the indicator density. -/
private noncomputable abbrev c1 : ℝ → ℝ := fun t => 2 * E0 t

/-- The pulse response is almost everywhere nonnegative. -/
private theorem hc1_nonneg : ∀ᵐ t ∂nutest, 0 ≤ c1 t :=
  hE0_nonneg.mono fun t ht => mul_nonneg (by norm_num) ht

/-- The pulse response is integrable. -/
private theorem hc1_int : Integrable c1 nutest := hE0_int.const_mul 2

/-- The pulse response integrates to two. -/
private theorem hc1_int_eq : (∫ t in Ici 0, c1 t) = 2 := by
  have h : (∫ t in Ici 0, c1 t) = 2 * ∫ t in Ici 0, E0 t := integral_const_mul 2 E0
  rw [h, hDensB.2.1, mul_one]

/-- The pulse response has positive integral. -/
private theorem hc1_pos : 0 < ∫ t in Ici 0, c1 t := by
  rw [hc1_int_eq]
  norm_num

/-- Tracer transport with flow `3` and amount `6`. -/
private theorem hresp : nutest.withDensity (fun t => ENNReal.ofReal (3 * c1 t))
    = ENNReal.ofReal 6 • mutest := by
  rw [hμ_eq, show outletFlowTest = nutest.withDensity g0 from rfl,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_congr_ae
  refine ae_of_all _ fun t => ?_
  show ENNReal.ofReal (3 * c1 t) = ((ENNReal.ofReal 6 • g0)) t
  rw [Pi.smul_apply, smul_eq_mul]
  show ENNReal.ofReal (3 * c1 t) = ENNReal.ofReal 6 * ENNReal.ofReal (E0 t)
  have hring : 3 * c1 t = 6 * E0 t := by
    show 3 * (2 * E0 t) = 6 * E0 t
    ring
  rw [hring, ENNReal.ofReal_mul (show (0:ℝ) ≤ 6 by norm_num)]

/-- Pulse-test conclusions for the response `c1` with flow `3` and amount `6`. -/
private theorem hPulseC :
    let E : ℝ → ℝ := fun t => c1 t / ∫ s in Ici 0, c1 s
    3 * (∫ t in Ici 0, c1 t) = 6 ∧
    mutest = nutest.withDensity (fun t => ENNReal.ofReal (E t)) ∧
    HasPDF id Ptest volume ∧ (∀ᵐ t ∂nutest, 0 ≤ E t) ∧ Integrable E nutest ∧
    (∫ t in Ici 0, E t) = 1 ∧
    (∀ t : ℝ, 0 ≤ t → Ftest t = ∫ s in Icc 0 t, E s) ∧
    pdf id Ptest nutest =ᵐ[nutest] fun t => ENNReal.ofReal (E t) :=
  hthB.2.2.2.2.2.2.2 c1 3 6 (by norm_num) (by norm_num) hc1_nonneg hc1_int
    hc1_pos hresp

/-- Complete recovery: flow times response integral equals injected amount. -/
private theorem testC_recovery : 3 * (∫ t in Ici 0, c1 t) = 6 :=
  hPulseC.1

/-- The normalized pulse response integrates to one. -/
private theorem testC_normalized : (∫ t in Ici 0, (c1 t / ∫ s in Ici 0, c1 s)) = 1 :=
  hPulseC.2.2.2.2.2.1

/-- The pdf is the normalized pulse response almost everywhere. -/
private theorem testC_pdf : pdf id Ptest nutest
    =ᵐ[nutest] fun t => ENNReal.ofReal (c1 t / ∫ s in Ici 0, c1 s) :=
  hPulseC.2.2.2.2.2.2.2

end MathlibExtTest.Chemistry.ExitAgeDistribution
