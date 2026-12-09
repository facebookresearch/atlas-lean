/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.TransmissionDivergenceMixedPoisson
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import MathlibExt.Probability.Distributions.Gamma

/-!
# Tests for transmission divergence as a mixed Poisson count

Concrete instance with gamma generation-time law `gammaMeasure 4 2` (mean `2`,
variance `1`), genome length `3` and mutation rate `5`: the joint law is the
composition-product with the Poisson kernel of rate `15 * g`, and the corollaries
below instantiate the mean, variance, zero-class and gamma conclusions.
The comparison conclusion is exercised on the iterated composition-product that
additionally carries a second Poisson count of rate `15 * (g + 1)` with constant
within-host time `1`, giving a mean gap of `15`.
-/

namespace DomainsTest.Biology.TransmissionDivergenceMixedPoisson

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private lemma measurable_testKernel :
    Measurable (fun g : ℝ => poissonMeasure (Real.toNNReal (3 * 5 * g))) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hfn : (fun g : ℝ => poissonMeasure (Real.toNNReal (3 * 5 * g)) s)
      = fun g => ∑' n : ℕ, ENNReal.ofReal
        (Real.exp (-(((Real.toNNReal (3 * 5 * g)) : ℝ≥0) : ℝ))
          * (((Real.toNNReal (3 * 5 * g)) : ℝ≥0) : ℝ) ^ n / (Nat.factorial n : ℝ))
        * s.indicator 1 n := by
    funext g
    rw [poissonMeasure, Measure.sum_apply _ hs]
    congr with n
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  rw [hfn]
  refine Measurable.tsum fun n => ?_
  refine Measurable.mul ?_ measurable_const
  refine Measurable.ennreal_ofReal ?_
  have hrate : Measurable
      (fun g : ℝ => (((Real.toNNReal (3 * 5 * g)) : ℝ≥0) : ℝ)) := by
    refine NNReal.continuous_coe.measurable.comp ?_
    refine measurable_real_toNNReal.comp ?_
    exact measurable_const.mul measurable_id
  have hexp : Measurable
      (fun g : ℝ => Real.exp (-(((Real.toNNReal (3 * 5 * g)) : ℝ≥0) : ℝ))) :=
    Real.continuous_exp.measurable.comp (measurable_neg.comp hrate)
  exact (hexp.mul (hrate.pow_const n)).div_const _

private noncomputable def testKernel : Kernel ℝ ℕ :=
  ⟨fun g => poissonMeasure (Real.toNNReal (3 * 5 * g)), measurable_testKernel⟩

private instance test_Wprob : IsProbabilityMeasure (gammaMeasure 4 2) :=
  isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)

private instance test_markov : IsMarkovKernel testKernel := by
  refine ⟨fun g => ?_⟩
  have h : testKernel g = poissonMeasure (Real.toNNReal (3 * 5 * g)) := rfl
  rw [h]
  exact inferInstance

private lemma test_Glaw : HasLaw Prod.fst (gammaMeasure 4 2)
    (gammaMeasure 4 2 ⊗ₘ testKernel) :=
  ⟨measurable_fst.aemeasurable, Measure.fst_compProd _ _⟩

private lemma test_Wnn : ∀ᵐ g ∂(gammaMeasure 4 2), 0 ≤ g :=
  ae_nonneg_gammaMeasure 4 2

private lemma test_Gint :
    Integrable Prod.fst (gammaMeasure 4 2 ⊗ₘ testKernel) :=
  test_Glaw.integrable_comp
    (integrable_id_gammaMeasure (by norm_num) (by norm_num))

private lemma test_G2 :
    MemLp Prod.fst 2 (gammaMeasure 4 2 ⊗ₘ testKernel) := by
  have hmemW : MemLp id 2 (gammaMeasure 4 2) := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    exact integrable_sq_gammaMeasure (by norm_num) (by norm_num)
  exact test_Glaw.memLp_comp hmemW

private lemma test_Kcond :
    ⇑(condDistrib Prod.snd Prod.fst (gammaMeasure 4 2 ⊗ₘ testKernel))
      =ᵐ[(gammaMeasure 4 2 ⊗ₘ testKernel).map Prod.fst]
      fun g : ℝ => poissonMeasure (Real.toNNReal (3 * 5 * g)) := by
  have hjoint : (gammaMeasure 4 2 ⊗ₘ testKernel).map
        (fun x => (Prod.fst x, Prod.snd x))
      = (gammaMeasure 4 2 ⊗ₘ testKernel).map Prod.fst ⊗ₘ testKernel := by
    have e1 : (fun x : ℝ × ℕ => (Prod.fst x, Prod.snd x)) = id := rfl
    rw [e1, Measure.map_id, test_Glaw.map_eq]
  have hcond := condDistrib_ae_eq_of_measure_eq_compProd
    (X := Prod.fst) (Y := Prod.snd) (μ := gammaMeasure 4 2 ⊗ₘ testKernel)
    (measurable_fst.aemeasurable) (measurable_snd.aemeasurable)
    (κ := testKernel) hjoint
  have hcoerce : ⇑(condDistrib Prod.snd Prod.fst
        (gammaMeasure 4 2 ⊗ₘ testKernel))
        =ᵐ[(gammaMeasure 4 2 ⊗ₘ testKernel).map Prod.fst] ⇑testKernel :=
    hcond
  exact hcoerce

theorem test_law :
    HasLaw Prod.snd
      (WantedExt.Biology.TransmissionDivergenceMixedPoissonWanted.transmissionDivergenceLaw
        (gammaMeasure 4 2) 3 5)
      (gammaMeasure 4 2 ⊗ₘ testKernel) := by
  have hmain :=
    WantedExt.Biology.TransmissionDivergenceMixedPoissonWanted.transmission_divergence_mixed_poisson
      (gammaMeasure 4 2 ⊗ₘ testKernel) Prod.snd Prod.fst (gammaMeasure 4 2)
      3 5 (by norm_num) (by norm_num) measurable_snd measurable_fst
      test_Wnn test_Glaw test_Kcond test_Gint test_G2
  obtain ⟨hlaw, _, _, _, _, _, _, _⟩ := hmain
  exact hlaw

theorem test_regularity :
    Integrable (fun ω : ℝ × ℕ => ((Prod.snd ω : ℕ) : ℝ))
        (gammaMeasure 4 2 ⊗ₘ testKernel)
      ∧ MemLp (fun ω : ℝ × ℕ => ((Prod.snd ω : ℕ) : ℝ)) 2
        (gammaMeasure 4 2 ⊗ₘ testKernel) := by
  have hmain :=
    WantedExt.Biology.TransmissionDivergenceMixedPoissonWanted.transmission_divergence_mixed_poisson
      (gammaMeasure 4 2 ⊗ₘ testKernel) Prod.snd Prod.fst (gammaMeasure 4 2)
      3 5 (by norm_num) (by norm_num) measurable_snd measurable_fst
      test_Wnn test_Glaw test_Kcond test_Gint test_G2
  obtain ⟨_, hint, hmem, _, _, _, _, _⟩ := hmain
  exact ⟨hint, hmem⟩

theorem test_mean :
    (∫ ω, ((Prod.snd ω : ℕ) : ℝ) ∂(gammaMeasure 4 2 ⊗ₘ testKernel))
      = (3 * 5) * ∫ ω, Prod.fst ω ∂(gammaMeasure 4 2 ⊗ₘ testKernel) := by
  have hmain :=
    WantedExt.Biology.TransmissionDivergenceMixedPoissonWanted.transmission_divergence_mixed_poisson
      (gammaMeasure 4 2 ⊗ₘ testKernel) Prod.snd Prod.fst (gammaMeasure 4 2)
      3 5 (by norm_num) (by norm_num) measurable_snd measurable_fst
      test_Wnn test_Glaw test_Kcond test_Gint test_G2
  obtain ⟨_, _, _, hmean, _, _, _, _⟩ := hmain
  exact hmean

theorem test_variance :
    variance (fun ω : ℝ × ℕ => ((Prod.snd ω : ℕ) : ℝ))
        (gammaMeasure 4 2 ⊗ₘ testKernel)
      = (3 * 5) * (∫ ω, Prod.fst ω ∂(gammaMeasure 4 2 ⊗ₘ testKernel))
        + (3 * 5) ^ 2 * variance Prod.fst
          (gammaMeasure 4 2 ⊗ₘ testKernel) := by
  have hmain :=
    WantedExt.Biology.TransmissionDivergenceMixedPoissonWanted.transmission_divergence_mixed_poisson
      (gammaMeasure 4 2 ⊗ₘ testKernel) Prod.snd Prod.fst (gammaMeasure 4 2)
      3 5 (by norm_num) (by norm_num) measurable_snd measurable_fst
      test_Wnn test_Glaw test_Kcond test_Gint test_G2
  obtain ⟨_, _, _, _, hvar, _, _, _⟩ := hmain
  exact hvar

theorem test_zero :
    (gammaMeasure 4 2 ⊗ₘ testKernel).real {ω | Prod.snd ω = 0}
      = ∫ ω, Real.exp (-((3 * 5) * Prod.fst ω))
        ∂(gammaMeasure 4 2 ⊗ₘ testKernel) := by
  have hmain :=
    WantedExt.Biology.TransmissionDivergenceMixedPoissonWanted.transmission_divergence_mixed_poisson
      (gammaMeasure 4 2 ⊗ₘ testKernel) Prod.snd Prod.fst (gammaMeasure 4 2)
      3 5 (by norm_num) (by norm_num) measurable_snd measurable_fst
      test_Wnn test_Glaw test_Kcond test_Gint test_G2
  obtain ⟨_, _, _, _, _, hzero, _, _⟩ := hmain
  exact hzero

theorem test_gamma :
    (gammaMeasure 4 2 ⊗ₘ testKernel).real {ω | Prod.snd ω = 0}
      = (1 + (3 * 5) * (1 : ℝ) ^ 2 / 2) ^ (-((2 : ℝ) ^ 2 / 1 ^ 2)) := by
  have hmain :=
    WantedExt.Biology.TransmissionDivergenceMixedPoissonWanted.transmission_divergence_mixed_poisson
      (gammaMeasure 4 2 ⊗ₘ testKernel) Prod.snd Prod.fst (gammaMeasure 4 2)
      3 5 (by norm_num) (by norm_num) measurable_snd measurable_fst
      test_Wnn test_Glaw test_Kcond test_Gint test_G2
  obtain ⟨_, _, _, _, _, _, hgamma, _⟩ := hmain
  have hWg : gammaMeasure 4 2
      = gammaMeasure ((2 : ℝ) ^ 2 / 1 ^ 2) ((2 : ℝ) / 1 ^ 2) := by
    congr <;> norm_num
  exact hgamma 2 1 (by norm_num) (by norm_num) hWg

private lemma measurable_testKernel2 :
    Measurable (fun p : ℝ × ℕ => poissonMeasure (Real.toNNReal (3 * 5 * (p.1 + 1)))) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hfn : (fun p : ℝ × ℕ => poissonMeasure (Real.toNNReal (3 * 5 * (p.1 + 1))) s)
      = fun p => ∑' n : ℕ, ENNReal.ofReal
        (Real.exp (-(((Real.toNNReal (3 * 5 * (p.1 + 1))) : ℝ≥0) : ℝ))
          * (((Real.toNNReal (3 * 5 * (p.1 + 1))) : ℝ≥0) : ℝ) ^ n / (Nat.factorial n : ℝ))
        * s.indicator 1 n := by
    funext p
    rw [poissonMeasure, Measure.sum_apply _ hs]
    congr with n
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  rw [hfn]
  refine Measurable.tsum fun n => ?_
  refine Measurable.mul ?_ measurable_const
  refine Measurable.ennreal_ofReal ?_
  have hrate : Measurable
      (fun p : ℝ × ℕ => (((Real.toNNReal (3 * 5 * (p.1 + 1))) : ℝ≥0) : ℝ)) := by
    refine NNReal.continuous_coe.measurable.comp ?_
    refine measurable_real_toNNReal.comp ?_
    exact measurable_const.mul (measurable_fst.add_const 1)
  have hexp : Measurable
      (fun p : ℝ × ℕ => Real.exp (-(((Real.toNNReal (3 * 5 * (p.1 + 1))) : ℝ≥0) : ℝ))) :=
    Real.continuous_exp.measurable.comp (measurable_neg.comp hrate)
  exact (hexp.mul (hrate.pow_const n)).div_const _

private noncomputable def testKernel2 : Kernel (ℝ × ℕ) ℕ :=
  ⟨fun p => poissonMeasure (Real.toNNReal (3 * 5 * (p.1 + 1))), measurable_testKernel2⟩

private instance test_markov2 : IsMarkovKernel testKernel2 := by
  refine ⟨fun p => ?_⟩
  have h : testKernel2 p = poissonMeasure (Real.toNNReal (3 * 5 * (p.1 + 1))) := rfl
  rw [h]
  exact inferInstance

private lemma test2_fst_law :
    HasLaw Prod.fst (gammaMeasure 4 2 ⊗ₘ testKernel)
      ((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2) :=
  ⟨measurable_fst.aemeasurable, Measure.fst_compProd _ _⟩

private lemma test2_Glaw :
    HasLaw (fun ω : (ℝ × ℕ) × ℕ => ω.1.1) (gammaMeasure 4 2)
      ((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2) :=
  test_Glaw.fun_comp test2_fst_law

private lemma test2_Gint :
    Integrable (fun ω : (ℝ × ℕ) × ℕ => ω.1.1)
      ((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2) :=
  test2_fst_law.integrable_comp test_Gint

private lemma test2_G2 :
    MemLp (fun ω : (ℝ × ℕ) × ℕ => ω.1.1) 2
      ((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2) :=
  test2_fst_law.memLp_comp test_G2

private lemma test2_Kcond :
    ⇑(condDistrib (fun ω : (ℝ × ℕ) × ℕ => ω.1.2) (fun ω : (ℝ × ℕ) × ℕ => ω.1.1)
        ((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2))
      =ᵐ[(((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2).map
        (fun ω : (ℝ × ℕ) × ℕ => ω.1.1))]
      fun g : ℝ => poissonMeasure (Real.toNNReal (3 * 5 * g)) := by
  have hjoint : (((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2).map
        (fun ω : (ℝ × ℕ) × ℕ => (ω.1.1, ω.1.2)))
      = (((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2).map
        (fun ω : (ℝ × ℕ) × ℕ => ω.1.1)) ⊗ₘ testKernel := by
    have hfst : (((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2).map Prod.fst)
        = (gammaMeasure 4 2 ⊗ₘ testKernel) := Measure.fst_compProd _ _
    have hpair : (fun ω : (ℝ × ℕ) × ℕ => (ω.1.1, ω.1.2)) = Prod.fst := rfl
    rw [hpair, hfst, test2_Glaw.map_eq]
  have hcond := condDistrib_ae_eq_of_measure_eq_compProd
    (X := fun ω : (ℝ × ℕ) × ℕ => ω.1.1) (Y := fun ω : (ℝ × ℕ) × ℕ => ω.1.2)
    (μ := ((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2))
    ((measurable_fst.comp measurable_fst).aemeasurable)
    ((measurable_snd.comp measurable_fst).aemeasurable)
    (κ := testKernel) hjoint
  have hcoerce : ⇑(condDistrib (fun ω : (ℝ × ℕ) × ℕ => ω.1.2)
        (fun ω : (ℝ × ℕ) × ℕ => ω.1.1)
        ((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2))
        =ᵐ[(((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2).map
        (fun ω : (ℝ × ℕ) × ℕ => ω.1.1))] ⇑testKernel :=
    hcond
  exact hcoerce

private lemma test2_Sint :
    Integrable (fun ω : (ℝ × ℕ) × ℕ => ω.1.1 + 1)
      ((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2) :=
  test2_Gint.add (integrable_const 1)

private lemma test2_S2 :
    MemLp (fun ω : (ℝ × ℕ) × ℕ => ω.1.1 + 1) 2
      ((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2) :=
  test2_G2.add (memLp_const 1)

private lemma compProd_map_fst {α γ β : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    [MeasurableSpace β] (μ : Measure α) [SFinite μ] (κ' : Kernel γ β)
    [IsSFiniteKernel κ'] (f : α → γ) (κ₂ : Kernel α β) [IsSFiniteKernel κ₂]
    (hf : Measurable f) (hκ : ∀ a, κ₂ a = κ' (f a)) :
    (μ ⊗ₘ κ₂).map (fun p : α × β => (f p.1, p.2)) = (μ.map f) ⊗ₘ κ' := by
  have hfF : Measurable (fun p : α × β => (f p.1, p.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hfF hs, Measure.compProd_apply (hfF hs), Measure.compProd_apply hs]
  have hpre : ∀ a : α, Prod.mk a ⁻¹' ((fun p : α × β => (f p.1, p.2)) ⁻¹' s)
      = Prod.mk (f a) ⁻¹' s := fun a => rfl
  simp_rw [hpre, hκ]
  rw [lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]

private lemma test2_Kwh_joint :
    (((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2).map
        (fun ω : (ℝ × ℕ) × ℕ => (ω.1.1 + 1, ω.2)))
      = (((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2).map
        (fun ω : (ℝ × ℕ) × ℕ => ω.1.1 + 1)) ⊗ₘ testKernel := by
  have hκ : ∀ p : ℝ × ℕ, testKernel2 p = testKernel (p.1 + 1) := fun p => rfl
  have hbase := compProd_map_fst (gammaMeasure 4 2 ⊗ₘ testKernel) testKernel
    (fun p : ℝ × ℕ => p.1 + 1) testKernel2 (measurable_fst.add_const 1) hκ
  have hfst : (((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2).map Prod.fst)
      = (gammaMeasure 4 2 ⊗ₘ testKernel) := Measure.fst_compProd _ _
  have hS : (fun ω : (ℝ × ℕ) × ℕ => ω.1.1 + 1)
      = (fun p : ℝ × ℕ => p.1 + 1) ∘ Prod.fst := rfl
  have hmapS : (((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2).map
        (fun ω : (ℝ × ℕ) × ℕ => ω.1.1 + 1))
      = (gammaMeasure 4 2 ⊗ₘ testKernel).map (fun p : ℝ × ℕ => p.1 + 1) := by
    rw [hS, ← Measure.map_map (measurable_fst.add_const 1) measurable_fst, hfst]
  rw [hmapS]
  exact hbase

private lemma test2_Kwhcond :
    ⇑(condDistrib Prod.snd (fun ω : (ℝ × ℕ) × ℕ => ω.1.1 + 1)
        ((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2))
      =ᵐ[(((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2).map
        (fun ω : (ℝ × ℕ) × ℕ => ω.1.1 + 1))]
      fun g : ℝ => poissonMeasure (Real.toNNReal ((3 * 5) * g)) := by
  have hcond := condDistrib_ae_eq_of_measure_eq_compProd
    (X := fun ω : (ℝ × ℕ) × ℕ => ω.1.1 + 1) (Y := Prod.snd)
    (μ := ((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2))
    (((measurable_fst.comp measurable_fst).add_const 1).aemeasurable)
    (measurable_snd.aemeasurable)
    (κ := testKernel) test2_Kwh_joint
  have hcoerce : ⇑(condDistrib Prod.snd (fun ω : (ℝ × ℕ) × ℕ => ω.1.1 + 1)
        ((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2))
        =ᵐ[(((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2).map
        (fun ω : (ℝ × ℕ) × ℕ => ω.1.1 + 1))] ⇑testKernel :=
    hcond
  exact hcoerce

theorem test_comparison :
    (∫ ω, ((ω.1.2 : ℕ) : ℝ) ∂((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2)) + 15
        = (∫ ω, ((ω.2 : ℕ) : ℝ) ∂((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2))
      ∧ (∫ ω, ((ω.1.2 : ℕ) : ℝ) ∂((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2))
        < (∫ ω, ((ω.2 : ℕ) : ℝ) ∂((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2))
      ∧ ((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2).real {ω | ω.2 = 0}
        ≤ ((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2).real {ω | ω.1.2 = 0}
      ∧ ∀ n : ℕ, ((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2).real {ω | n ≤ ω.1.2}
        ≤ ((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2).real {ω | n ≤ ω.2} := by
  have hmain :=
    WantedExt.Biology.TransmissionDivergenceMixedPoissonWanted.transmission_divergence_mixed_poisson
      (((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2))
      (fun ω : (ℝ × ℕ) × ℕ => ω.1.2) (fun ω : (ℝ × ℕ) × ℕ => ω.1.1)
      (gammaMeasure 4 2) 3 5 (by norm_num) (by norm_num)
      (measurable_snd.comp measurable_fst) (measurable_fst.comp measurable_fst)
      test_Wnn test2_Glaw test2_Kcond test2_Gint test2_G2
  obtain ⟨_, _, _, hmeanK, _, _, _, hcomp⟩ := hmain
  have hC := hcomp (fun _ : (ℝ × ℕ) × ℕ => (1 : ℝ)) Prod.snd measurable_const
    measurable_snd (ae_of_all _ fun _ => zero_le_one) test2_Sint test2_S2 test2_Kwhcond
  obtain ⟨_, _, hmeanWh, _, _, hzerole, htail⟩ := hC
  have hone : (∫ _ : (ℝ × ℕ) × ℕ, (1 : ℝ)
      ∂(((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2))) = 1 := by simp
  have hEadd : (∫ ω : (ℝ × ℕ) × ℕ, ω.1.1 + 1
      ∂(((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2)))
      = (∫ ω : (ℝ × ℕ) × ℕ, ω.1.1 ∂(((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2))) + 1 := by
    have hadd := integral_add test2_Gint (integrable_const (1 : ℝ))
    rw [hone] at hadd
    exact hadd
  have hc15 : (3 * 5 : ℝ) = 15 := by norm_num
  have hgap : (∫ ω, ((ω.1.2 : ℕ) : ℝ)
      ∂(((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2))) + 15
      = (∫ ω, ((ω.2 : ℕ) : ℝ) ∂(((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2))) := by
    rw [hmeanK, hmeanWh, hEadd, hc15]
    ring
  have hlt : (∫ ω, ((ω.1.2 : ℕ) : ℝ)
      ∂(((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2)))
      < (∫ ω, ((ω.2 : ℕ) : ℝ) ∂(((gammaMeasure 4 2 ⊗ₘ testKernel) ⊗ₘ testKernel2))) := by
    have h15 : (0 : ℝ) < 15 := by norm_num
    linarith
  exact ⟨hgap, hlt, hzerole, htail⟩

end DomainsTest.Biology.TransmissionDivergenceMixedPoisson
