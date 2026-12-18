/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.RandomFitnessGenerations
public import MathlibExt.Probability.StableDistribution
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Domains.Biology.CancerGenomics.RandomFitnessGenerationsMeanFromAsymptotics

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Stable Laplace limit of the first generation

The compound Poisson law of the first generation has a positive stable limit under the
normalization of Theorem 2.

## References

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 1.1, Theorem 2 and Eq. (1.1), with the constant of Eq. (3.8) and the
tail remark after Theorem 2; proof in Section 3.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction ENNReal
open Domains.Biology.CancerGenomics.RandomFitnessGenerations
open MathlibExt.Probability.LinearBirthDeath
open MathlibExt.Probability.StableDistribution

namespace WantedExt.Biology.CancerGenomics.RandomFitnessGenerationsWanted

/-! ### Compound Poisson Laplace transform -/

private lemma lintegral_convPow_mul {M : Type*} [AddCommMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] [MeasurableSingletonClass M] (μ : Measure M) [SFinite μ]
    {f : M → ℝ≥0∞} (hf : Measurable f) (hf₀ : f 0 = 1)
    (hfadd : ∀ x y, f (x + y) = f x * f y) (n : ℕ) :
    ∫⁻ x, f x ∂(μ.convPow n) = (∫⁻ x, f x ∂μ) ^ n := by
  induction n with
  | zero => simp [Measure.convPow_zero, hf₀]
  | succ n ih =>
    rw [Measure.convPow_succ, Measure.lintegral_conv hf]
    simp_rw [hfadd, lintegral_const_mul _ hf]
    rw [lintegral_mul_const _ hf, ih, pow_succ]

private lemma lintegral_compoundPoissonLaw (η : Measure ℕ) [IsFiniteMeasure η]
    {f : ℕ → ℝ≥0∞} (hf : Measurable f) (hf₀ : f 0 = 1)
    (hfadd : ∀ x y, f (x + y) = f x * f y) (hf₁ : ∀ x, f x ≤ 1) :
    ∫⁻ n, f n ∂(compoundPoissonLaw η) =
      ENNReal.ofReal (exp ((∫⁻ n, f n ∂η).toReal - η.real univ)) := by
  let F := ∫⁻ n, f n ∂η
  have hF : F ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top η univ) (by
    simpa using lintegral_mono (μ := η) hf₁)
  have hs : HasSum (fun n : ℕ => exp (-η.real univ) * (F.toReal ^ n / n.factorial))
      (exp (F.toReal - η.real univ)) := by
    rw [sub_eq_add_neg, add_comm, exp_add]
    simpa only [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp F.toReal).mul_left (exp (-η.real univ))
  rw [compoundPoissonLaw, lintegral_sum_measure, ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
  refine tsum_congr fun n => ?_
  rw [lintegral_smul_measure, lintegral_convPow_mul η hf hf₀ hfadd]
  change ENNReal.ofReal (exp (-η.real univ) / n.factorial) * F ^ n = _
  nth_rw 1 [← ENNReal.ofReal_toReal hF]
  rw [← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private lemma probability_compoundPoissonLaw (η : Measure ℕ) [IsFiniteMeasure η] :
    IsProbabilityMeasure (compoundPoissonLaw η) := by
  refine ⟨?_⟩
  simpa [measureReal_def] using lintegral_compoundPoissonLaw η (f := fun _ => 1)
    measurable_const rfl (fun _ _ => by simp) (fun _ => le_rfl)

private lemma integral_compoundPoissonLaw_exp (η : Measure ℕ) [IsFiniteMeasure η]
    {q : ℝ} (hq : 0 ≤ q) :
    ∫ n : ℕ, exp (-(q * n)) ∂(compoundPoissonLaw η) =
      exp (-(∫ n : ℕ, 1 - exp (-(q * n)) ∂η)) := by
  let f : ℕ → ℝ := fun n => exp (-(q * n))
  have hf : Measurable f := Measurable.of_discrete
  have hf₁ (n : ℕ) : f n ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq (Nat.cast_nonneg n)))
  have hint : Integrable f η := (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun n => by rw [Real.norm_of_nonneg (exp_pos _).le]; exact hf₁ n)
  have hcp := lintegral_compoundPoissonLaw η (f := fun n => ENNReal.ofReal (f n))
    hf.ennreal_ofReal (by simp [f])
    (fun m n => by
      rw [← ENNReal.ofReal_mul (exp_pos _).le]
      simp [f, Nat.cast_add, mul_add, exp_add, mul_comm])
    (fun n => by simpa using ENNReal.ofReal_le_ofReal (hf₁ n))
  have hfint : 0 ≤ ∫ n, f n ∂η := integral_nonneg fun _ => (exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => (exp_pos _).le), ENNReal.toReal_ofReal hfint] at hcp
  have hreal := congrArg ENNReal.toReal hcp
  rw [← integral_toReal hf.ennreal_ofReal.aemeasurable (by simp),
    ENNReal.toReal_ofReal (exp_pos _).le] at hreal
  have hto (n : ℕ) : (ENNReal.ofReal (f n)).toReal = f n :=
    ENNReal.toReal_ofReal (exp_pos _).le
  simp_rw [hto] at hreal
  rw [integral_sub (integrable_const 1) hint, integral_const, smul_eq_mul, mul_one, neg_sub]
  exact hreal

private lemma measurable_prob (a d t : ℝ) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ => prob (a + p.2) d (t - p.1) n) := by
  have he : MeasurableSet {p : ℝ × ℝ | a + p.2 = d} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hα : Measurable (fun p : ℝ × ℝ => extinctionProb (a + p.2) d (t - p.1)) := by
    unfold extinctionProb
    exact Measurable.ite he (by fun_prop) (by fun_prop)
  have hβ : Measurable (fun p : ℝ × ℝ => geomRatio (a + p.2) d (t - p.1)) := by
    unfold geomRatio
    exact Measurable.ite he (by fun_prop) (by fun_prop)
  cases n <;> simp only [prob] <;> fun_prop

private lemma lintegral_firstClusterIntensity {V a d u b G t : ℝ} {g : ℝ → ℝ}
    (hV : 0 ≤ V) (hd : 0 ≤ d) (hda : d < a) (hu : 0 ≤ u) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G)
    {f : ℕ → ℝ} :
    ∫⁻ n, ENNReal.ofReal (f n) ∂(firstClusterIntensity V a d u b g t) =
      ∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal (u * V * exp ((a - d) * p.1) * g p.2) *
          ∑' n, ENNReal.ofReal (prob (a + p.2) d (t - p.1) n * f n)
        ∂((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 b))) := by
  let μ := (volume.restrict (Ioc (0 : ℝ) t)).prod (volume.restrict (Ioc (0 : ℝ) b))
  let w : ℝ × ℝ → ℝ := fun p => exp ((a - d) * p.1) * g p.2
  let P : ℕ → ℝ × ℝ → ℝ := fun n p => prob (a + p.2) d (t - p.1) n
  have hw : Measurable w := by unfold w; fun_prop
  have hP (n : ℕ) : Measurable (P n) := measurable_prob a d t n
  have hmem : ∀ᵐ p : ℝ × ℝ ∂μ, p.1 ∈ Icc 0 t ∧ p.2 ∈ Icc 0 b := by
    dsimp [μ]
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    exact ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
  have hpb (p : ℝ × ℝ) (hp : p.1 ∈ Icc 0 t ∧ p.2 ∈ Icc 0 b) : 0 ≤ a + p.2 :=
    add_nonneg (hd.trans hda.le) hp.2.1
  have hnn (n : ℕ) : 0 ≤ᵐ[μ] fun p => w p * P n p := by
    filter_upwards [hmem] with p hp
    exact mul_nonneg (mul_nonneg (exp_pos _).le (hg _ hp.2).1)
      (prob_nonneg (hpb p hp) hd (sub_nonneg.mpr hp.1.2) n)
  have hwi (n : ℕ) : Integrable (fun p => w p * P n p) μ := by
    refine (integrable_const (exp ((a - d) * t) * G)).mono'
      (hw.mul (hP n)).aestronglyMeasurable ?_
    filter_upwards [hmem, hnn n] with p hp hn
    rw [Real.norm_of_nonneg (show 0 ≤ w p * P n p from hn)]
    have hpn := prob_nonneg (hpb p hp) hd (sub_nonneg.mpr hp.1.2)
    have hsum := hasSum_prob (hpb p hp) hd (sub_nonneg.mpr hp.1.2)
    have hP₁ : P n p ≤ 1 := hsum.tsum_eq ▸ hsum.summable.le_tsum n (fun i _ => hpn i)
    have hs := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp.1.2 (sub_nonneg.mpr hda.le))
    calc
      w p * P n p ≤ w p * 1 :=
        mul_le_mul_of_nonneg_left hP₁ (mul_nonneg (exp_pos _).le (hg _ hp.2).1)
      _ ≤ _ := by
        rw [mul_one]
        exact mul_le_mul hs (hg _ hp.2).2 (hg _ hp.2).1 (exp_pos _).le
  have hcoeff (n : ℕ) :
      ENNReal.ofReal (u * V * ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..b,
        exp ((a - d) * s) * g x * prob (a + x) d (t - s) n) =
        ∫⁻ p, ENNReal.ofReal (u * V * (w p * P n p)) ∂μ := by
    rw [intervalIntegral.integral_of_le ht]
    simp_rw [intervalIntegral.integral_of_le hb]
    rw [← integral_prod (fun p => w p * P n p) (hwi n), ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal ((hwi n).const_mul _)]
    exact (hnn n).mono fun p hp => mul_nonneg (mul_nonneg hu hV) hp
  rw [firstClusterIntensity, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac, hcoeff]
  have hmul (n : ℕ) :
      (∫⁻ p, ENNReal.ofReal (u * V * (w p * P n p)) ∂μ) * ENNReal.ofReal (f n) =
        ∫⁻ p, ENNReal.ofReal (u * V * (w p * P n p)) * ENNReal.ofReal (f n) ∂μ :=
    (lintegral_mul_const _ ((hw.mul (hP n)).const_mul (u * V)).ennreal_ofReal).symm
  simp_rw [hmul]
  have hm (n : ℕ) : Measurable (fun p => ENNReal.ofReal (u * V * (w p * P n p)) *
      ENNReal.ofReal (f n)) :=
    (((hw.mul (hP n)).const_mul (u * V)).ennreal_ofReal.mul measurable_const)
  rw [← lintegral_tsum (fun n => (hm n).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [hmem] with p hp
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [mul_assoc (u * V), ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hu hV)
    (mul_nonneg (exp_pos _).le (hg _ hp.2).1)),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hu hV)
      (mul_nonneg (mul_nonneg (exp_pos _).le (hg _ hp.2).1)
        (prob_nonneg (hpb p hp) hd (sub_nonneg.mpr hp.1.2) n)))]
  congr 1
  ring

private lemma lintegral_firstClusterIntensity_eq {V a d u b G t : ℝ} {g : ℝ → ℝ}
    (hV : 0 ≤ V) (hd : 0 ≤ d) (hda : d < a) (hu : 0 ≤ u) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G)
    {f : ℕ → ℝ} (hf₀ : ∀ n, 0 ≤ f n) (hf₁ : ∀ n, f n ≤ 1)
    {F : ℝ × ℝ → ℝ} (hFm : Measurable F)
    (hF : ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 t → p.2 ∈ Icc 0 b →
      HasSum (fun n => prob (a + p.2) d (t - p.1) n * f n) (F p)) :
    ∫⁻ n, ENNReal.ofReal (f n) ∂(firstClusterIntensity V a d u b g t) =
      ENNReal.ofReal (u * V *
        ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..b, exp ((a - d) * s) * g x * F (s, x)) := by
  rw [lintegral_firstClusterIntensity hV hd hda hu hb ht hgm hg,
    intervalIntegral.integral_of_le ht]
  simp_rw [intervalIntegral.integral_of_le hb]
  let μ := (volume.restrict (Ioc (0 : ℝ) t)).prod (volume.restrict (Ioc (0 : ℝ) b))
  let w : ℝ × ℝ → ℝ := fun p => exp ((a - d) * p.1) * g p.2 * F p
  have hmem : ∀ᵐ p : ℝ × ℝ ∂μ, p.1 ∈ Icc 0 t ∧ p.2 ∈ Icc 0 b := by
    dsimp [μ]
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    exact ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
  have hn (p : ℝ × ℝ) (hs : p.1 ∈ Icc 0 t) (hx : p.2 ∈ Icc 0 b) (n : ℕ) :
      0 ≤ prob (a + p.2) d (t - p.1) n :=
    prob_nonneg (add_nonneg (hd.trans hda.le) hx.1) hd (sub_nonneg.mpr hs.2) n
  have hF₀ (p : ℝ × ℝ) (hs : p.1 ∈ Icc 0 t) (hx : p.2 ∈ Icc 0 b) : 0 ≤ F p :=
    (hF p hs hx).nonneg fun n => mul_nonneg (hn p hs hx n) (hf₀ n)
  have hwi : Integrable w μ := by
    refine (integrable_const (exp ((a - d) * t) * G)).mono'
      (show Measurable w from by unfold w; fun_prop).aestronglyMeasurable ?_
    filter_upwards [hmem] with p hp
    have hF₁ : F p ≤ 1 := hasSum_le
      (fun n => mul_le_of_le_one_right (hn p hp.1 hp.2 n) (hf₁ n)) (hF p hp.1 hp.2)
      (hasSum_prob (add_nonneg (hd.trans hda.le) hp.2.1) hd (sub_nonneg.mpr hp.1.2))
    have hg₀ := (hg _ hp.2).1
    rw [Real.norm_of_nonneg (show 0 ≤ w p from
      mul_nonneg (mul_nonneg (exp_pos _).le hg₀) (hF₀ p hp.1 hp.2))]
    calc
      w p ≤ exp ((a - d) * p.1) * g p.2 :=
        mul_le_of_le_one_right (mul_nonneg (exp_pos _).le hg₀) hF₁
      _ ≤ _ := mul_le_mul
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp.1.2 (sub_nonneg.mpr hda.le)))
        (hg _ hp.2).2 hg₀ (exp_pos _).le
  rw [← integral_prod w hwi, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hwi.const_mul _)]
  · apply lintegral_congr_ae
    filter_upwards [hmem] with p hp
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hn p hp.1 hp.2 n) (hf₀ n))
      (hF p hp.1 hp.2).summable, (hF p hp.1 hp.2).tsum_eq, ← ENNReal.ofReal_mul
      (mul_nonneg (mul_nonneg (mul_nonneg hu hV) (exp_pos _).le) (hg _ hp.2).1)]
    congr 1
    dsimp [w]
    ring
  · filter_upwards [hmem] with p hp
    exact mul_nonneg (mul_nonneg hu hV)
      (mul_nonneg (mul_nonneg (exp_pos _).le (hg _ hp.2).1) (hF₀ p hp.1 hp.2))

private lemma finite_firstClusterIntensity {V a d u b G t : ℝ} {g : ℝ → ℝ}
    (hV : 0 ≤ V) (hd : 0 ≤ d) (hda : d < a) (hu : 0 ≤ u) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G) :
    IsFiniteMeasure (firstClusterIntensity V a d u b g t) := by
  refine ⟨?_⟩
  have h := lintegral_firstClusterIntensity_eq hV hd hda hu hb ht hgm hg
    (f := fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl) (F := fun _ => 1) measurable_const
    (fun p hs hx => by
      simpa only [mul_one] using
        hasSum_prob (add_nonneg (hd.trans hda.le) hx.1) hd (sub_nonneg.mpr hs.2))
  simp only [ENNReal.ofReal_one, lintegral_one] at h
  rw [h]
  exact ENNReal.ofReal_lt_top

private noncomputable def cloneDeficit (B d r q : ℝ) : ℝ :=
  let E := exp ((B - d) * r)
  let D := 1 - exp (-q)
  E * D / (1 + B / (B - d) * (E - 1) * D)

private lemma hasSum_cloneDeficit {B d r q : ℝ} (hd : 0 ≤ d) (hBd : d < B)
    (hr : 0 ≤ r) (hq : 0 ≤ q) :
    HasSum (fun n : ℕ => prob B d r n * (1 - exp (-(q * n)))) (cloneDeficit B d r q) := by
  have hB := hd.trans hBd.le
  have hz : |exp (-q)| ≤ 1 := by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr hq)
  have h := (hasSum_prob hB hd hr).sub (hasSum_prob_mul_pow_of_ne hB hd hr hBd.ne' hz)
  convert h using 1
  · funext n
    have he : exp (-(q * n)) = exp (-q) ^ n := by
      rw [← exp_nat_mul]
      congr 1
      ring
    simp only [he, mul_sub, mul_one]
  · simp only [cloneDeficit, sub_sub_cancel]
    field_simp [hBd.ne']
    ring

private lemma integral_firstGenerationLaw_exp {V a d u b G t q : ℝ} {g : ℝ → ℝ}
    (hV : 0 ≤ V) (hd : 0 ≤ d) (hda : d < a) (hu : 0 ≤ u) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G) (hq : 0 ≤ q) :
    ∫ n : ℕ, exp (-(q * n)) ∂(firstGenerationLaw V a d u b g t) =
      exp (-(u * V * ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..b,
        exp ((a - d) * s) * g x * cloneDeficit (a + x) d (t - s) q)) := by
  let η := firstClusterIntensity V a d u b g t
  let _ : IsFiniteMeasure η := finite_firstClusterIntensity hV hd hda hu hb ht hgm hg
  rw [firstGenerationLaw, integral_compoundPoissonLaw_exp η hq]
  let f : ℕ → ℝ := fun n => 1 - exp (-(q * n))
  have hf₀ (n : ℕ) : 0 ≤ f n := sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq (Nat.cast_nonneg _))))
  have hf₁ (n : ℕ) : f n ≤ 1 := sub_le_self _ (exp_pos _).le
  have hf : Measurable f := Measurable.of_discrete
  have h := lintegral_firstClusterIntensity_eq hV hd hda hu hb ht hgm hg hf₀ hf₁
    (F := fun p => cloneDeficit (a + p.2) d (t - p.1) q) (by unfold cloneDeficit; fun_prop)
    (fun p hs hx => hasSum_cloneDeficit hd (hda.trans_le (le_add_of_nonneg_right hx.1))
      (sub_nonneg.mpr hs.2) hq)
  have hint : Integrable f η := (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun n => by rw [Real.norm_of_nonneg (hf₀ n)]; exact hf₁ n)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf₀)] at h
  have hnonneg : 0 ≤ u * V * ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..b,
      exp ((a - d) * s) * g x * cloneDeficit (a + x) d (t - s) q := by
    refine mul_nonneg (mul_nonneg hu hV) (intervalIntegral.integral_nonneg ht fun s hs => ?_)
    refine intervalIntegral.integral_nonneg hb fun x hx => ?_
    have hB := hda.trans_le (le_add_of_nonneg_right hx.1)
    exact mul_nonneg (mul_nonneg (exp_pos _).le (hg _ hx).1)
      ((hasSum_cloneDeficit hd hB (sub_nonneg.mpr hs.2) hq).nonneg
        fun n => mul_nonneg (prob_nonneg (hd.trans hB.le) hd (sub_nonneg.mpr hs.2) n) (hf₀ n))
  rw [ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf₀) hnonneg] at h
  rw [h]

/-! ### Centering mutation time and rescaling fitness -/

private lemma cloneDeficit_bounds {B d r q : ℝ} (hd : 0 ≤ d) (hBd : d < B)
    (hr : 0 ≤ r) (hq : 0 ≤ q) :
    0 ≤ cloneDeficit B d r q ∧ cloneDeficit B d r q ≤ 1 ∧
      cloneDeficit B d r q ≤ q * exp ((B - d) * r) := by
  have hD : 0 ≤ 1 - exp (-q) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr hq))
  have hE : 1 ≤ exp ((B - d) * r) := one_le_exp (mul_nonneg (sub_nonneg.mpr hBd.le) hr)
  have hB : 1 ≤ B / (B - d) := (le_div_iff₀ (sub_pos.mpr hBd)).mpr (by linarith)
  have hden : 1 ≤ 1 + B / (B - d) * (exp ((B - d) * r) - 1) * (1 - exp (-q)) :=
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg (zero_le_one.trans hB) (sub_nonneg.mpr hE)) hD)
  have hpos := zero_lt_one.trans_le hden
  unfold cloneDeficit
  refine ⟨div_nonneg (mul_nonneg (exp_pos _).le hD) hpos.le, (div_le_one hpos).mpr ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr hE)) hD
    have hD₁ : 1 - exp (-q) ≤ 1 := sub_le_self _ (exp_pos _).le
    linarith
  · calc
      _ ≤ exp ((B - d) * r) * (1 - exp (-q)) := div_le_self (mul_nonneg (exp_pos _).le hD) hden
      _ ≤ q * exp ((B - d) * r) := by
        rw [mul_comm q]
        gcongr
        linarith [Real.add_one_le_exp (-q)]

private noncomputable def centeredKernel (a d b θ : ℝ) (g : ℝ → ℝ) (t : ℝ)
    (p : ℝ × ℝ) : ℝ :=
  let c := log t / (a - d)
  let x := b - p.2 / t
  if p.1 ∈ Icc (-c) (t - c) ∧ p.2 ≤ b * t then
    exp ((a - d) * p.1) * g x * cloneDeficit (a + x) d (t - (p.1 + c))
      (θ * firstScale a d b t)
  else 0

private noncomputable def limitingKernel (a d b θ gb : ℝ) (p : ℝ × ℝ) : ℝ :=
  let W := θ * exp (-((a - d + b) * p.1) - p.2)
  exp ((a - d) * p.1) * gb * (W / (1 + (a + b) / (a - d + b) * W))

private lemma measurable_centeredKernel (a d b θ t : ℝ) {g : ℝ → ℝ} (hgm : Measurable g) :
    Measurable (centeredKernel a d b θ g t) := by
  unfold centeredKernel
  refine Measurable.ite ?_ (by unfold cloneDeficit; fun_prop) measurable_const
  exact (measurableSet_Icc.preimage measurable_fst).inter
    (measurableSet_Iic.preimage measurable_snd)

private lemma tendsto_log_div_time :
    Tendsto (fun t : ℝ => log t / t) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero

private lemma tendsto_center_div_time (l r : ℝ) :
    Tendsto (fun t : ℝ => (r + log t / l) / t) atTop (𝓝 0) := by
  have hr := tendsto_const_nhds.div_atTop (a := r) tendsto_id
  have h := hr.add (tendsto_log_div_time.div_const l)
  simpa only [id_eq, add_zero, zero_div, add_div, div_right_comm (log _) l] using h

private lemma scale_mul_growth {a d b t r y : ℝ} (hl : 0 < a - d) (ht : 0 < t) :
    firstScale a d b t * exp ((a + (b - y / t) - d) * (t - (r + log t / (a - d)))) =
      exp (-((a - d + b) * r) - y * (1 - (r + log t / (a - d)) / t)) := by
  rw [firstScale, Real.rpow_def_of_pos ht, ← exp_add, ← exp_add]
  congr 1
  field_simp [hl.ne', ht.ne']
  ring

private lemma exp_bound_of_min {D θ z k : ℝ} (h₀ : 0 ≤ k) (h₁ : k ≤ 1)
    (hD₁ : D ≤ 1) (hD₂ : D ≤ θ * exp z) :
    D ≤ max 1 θ * exp (k * z) := by
  by_cases hz : 0 ≤ z
  · exact hD₁.trans (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (one_le_exp (mul_nonneg h₀ hz)))
  · exact hD₂.trans (mul_le_mul (le_max_right _ _) (exp_le_exp.mpr (by nlinarith))
      (exp_pos _).le (zero_le_one.trans (le_max_left _ _)))

private lemma centeredKernel_bound {a d b θ G t : ℝ} {g : ℝ → ℝ}
    (hd : 0 ≤ d) (hda : d < a) (hb : 0 < b) (hθ : 0 < θ) (ht : 0 < t)
    (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G) (hc : log t / (a - d) ≤ t / 4)
    (p : ℝ × ℝ) (hy : 0 ≤ p.2) :
    ‖centeredKernel a d b θ g t p‖ ≤
      G * max 1 θ * exp (-(min (a - d) b / 2) * |p.1|) *
        exp (-(min ((a - d) / (2 * (a - d + b)) / 2) (1 / 8)) * p.2) := by
  set l := a - d
  set L := l + b
  set k := l / (2 * L)
  set κ := min l b / 2
  set δ := min (k / 2) (1 / 8 : ℝ)
  have hl : 0 < l := sub_pos.mpr hda
  have hL : 0 < L := add_pos hl hb
  have hk : 0 < k := div_pos hl (by positivity)
  have hk₁ : k ≤ 1 := (div_le_one (by positivity : 0 < 2 * L)).mpr (by dsimp [L]; linarith)
  have hkL : k * L = l / 2 := by dsimp [k]; field_simp
  have hκl : κ ≤ l / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hκb : κ ≤ b / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hδk : δ ≤ k / 2 := min_le_left _ _
  have hδ₀ : δ ≤ 1 / 8 := min_le_right _ _
  have hG := (hg 0 ⟨le_rfl, hb.le⟩).1.trans (hg 0 ⟨le_rfl, hb.le⟩).2
  let c := log t / l
  let s := p.1 + c
  let x := b - p.2 / t
  unfold centeredKernel
  by_cases hp : p.1 ∈ Icc (-c) (t - c) ∧ p.2 ≤ b * t
  · rw [ite_eq_left hp]
    have hs₀ : 0 ≤ s := by have := hp.1.1; dsimp [s]; linarith
    have hs₁ : s ≤ t := by have := hp.1.2; dsimp [s]; linarith
    have hx : x ∈ Icc 0 b := ⟨sub_nonneg.mpr ((div_le_iff₀ ht).mpr hp.2),
      sub_le_self _ (div_nonneg hy ht.le)⟩
    have hB := hda.trans_le (le_add_of_nonneg_right hx.1)
    let D := cloneDeficit (a + x) d (t - s) (θ * firstScale a d b t)
    have hq : 0 ≤ θ * firstScale a d b t :=
      mul_nonneg hθ.le (mul_nonneg (Real.rpow_nonneg ht.le _) (exp_pos _).le)
    obtain ⟨hD₀, hD₁, hD₂⟩ := cloneDeficit_bounds hd hB (sub_nonneg.mpr hs₁) hq
    have hw : D ≤ θ * exp (-(L * p.1) - p.2 * (1 - s / t)) := by
      refine hD₂.trans_eq ?_
      rw [mul_assoc, scale_mul_growth hl ht]
    change ‖exp (l * p.1) * g x * D‖ ≤ G * max 1 θ * exp (-κ * |p.1|) * exp (-δ * p.2)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le (hg x hx).1) hD₀)]
    have hbound : exp (l * p.1) * D ≤ max 1 θ * exp (-κ * |p.1| - δ * p.2) := by
      rcases le_total p.1 0 with hr | hr
      · have hst : s / t ≤ 1 / 2 := (div_le_iff₀ ht).mpr (by dsimp [s, c]; linarith)
        have hw' : D ≤ θ * exp (-(L * p.1) - p.2 / 2) := hw.trans
          (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hθ.le)
        have hD := exp_bound_of_min hk.le hk₁ hD₁ hw'
        calc
          exp (l * p.1) * D ≤ exp (l * p.1) *
              (max 1 θ * exp (k * (-(L * p.1) - p.2 / 2))) :=
            mul_le_mul_of_nonneg_left hD (exp_pos _).le
          _ = max 1 θ * exp (l * p.1 + k * (-(L * p.1) - p.2 / 2)) := by
            rw [exp_add]; ring
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (le_max_left _ _))
            apply exp_le_exp.mpr
            rw [abs_of_nonpos hr]
            have he : l * p.1 + k * (-(L * p.1) - p.2 / 2) =
                (l - k * L) * p.1 - (k / 2) * p.2 := by ring
            rw [he, hkL]
            nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hκl) hr,
              mul_nonneg (sub_nonneg.mpr hδk) hy]
      · calc
          exp (l * p.1) * D ≤ exp (l * p.1) *
              (θ * exp (-(L * p.1) - p.2 * (1 - s / t))) :=
            mul_le_mul_of_nonneg_left hw (exp_pos _).le
          _ = θ * exp (-b * p.1 - p.2 * (1 - s / t)) := by
            rw [← mul_assoc, mul_comm (exp (l * p.1)) θ, mul_assoc, ← exp_add]
            congr 2
            simp only [L]
            ring
          _ ≤ _ := by
            apply mul_le_mul (le_max_right _ _) (exp_le_exp.mpr ?_) (exp_pos _).le
              (zero_le_one.trans (le_max_left _ _))
            rw [abs_of_nonneg hr]
            by_cases hst : s ≤ t / 2
            · have hst' : s / t ≤ 1 / 2 := (div_le_iff₀ ht).mpr (by linarith)
              nlinarith [mul_nonneg (show 0 ≤ b - κ by linarith) hr,
                mul_nonneg (show 0 ≤ 1 / 2 - δ by linarith) hy,
                mul_nonneg (show 0 ≤ 1 / 2 - s / t by linarith) hy]
            · have hrt : t / 4 ≤ p.1 := by dsimp [s, c] at hst; linarith
              have hsy : 0 ≤ 1 - s / t := sub_nonneg.mpr ((div_le_one ht).mpr hs₁)
              have hyt : p.2 / 8 ≤ (b / 2) * p.1 := by
                nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hrt), hp.2]
              nlinarith [mul_nonneg (sub_nonneg.mpr hκb) hr,
                mul_nonneg (sub_nonneg.mpr hδ₀) hy, mul_nonneg hy hsy]
    calc
      exp (l * p.1) * g x * D ≤ G * (exp (l * p.1) * D) := by
        rw [mul_right_comm, mul_comm _ (g x)]
        exact mul_le_mul_of_nonneg_right (hg x hx).2 (mul_nonneg (exp_pos _).le hD₀)
      _ ≤ G * (max 1 θ * exp (-κ * |p.1| - δ * p.2)) := mul_le_mul_of_nonneg_left hbound hG
      _ = _ := by rw [sub_eq_add_neg, exp_add]; simp only [neg_mul]; ring
  · rw [ite_eq_right hp, norm_zero]
    positivity

private lemma tendsto_centeredKernel {a d b θ : ℝ} {g : ℝ → ℝ}
    (hd : 0 ≤ d) (hda : d < a) (hb : 0 < b) (hθ : 0 < θ)
    (hgc : ContinuousWithinAt g (Iic b) b) (p : ℝ × ℝ) (hy : 0 ≤ p.2) :
    Tendsto (fun t => centeredKernel a d b θ g t p) atTop
      (𝓝 (limitingKernel a d b θ (g b) p)) := by
  set l := a - d
  set L := l + b
  have hl : 0 < l := sub_pos.mpr hda
  have hL : 0 < L := add_pos hl hb
  let c (t : ℝ) := log t / l
  let s (t : ℝ) := p.1 + c t
  let x (t : ℝ) := b - p.2 / t
  let q (t : ℝ) := θ * firstScale a d b t
  let E (t : ℝ) := exp ((a + x t - d) * (t - s t))
  let D (t : ℝ) := 1 - exp (-q t)
  let W := θ * exp (-(L * p.1) - p.2)
  have hst : Tendsto (fun t => s t / t) atTop (𝓝 0) := tendsto_center_div_time (a - d) p.1
  have hxt : Tendsto x atTop (𝓝 b) := by
    simpa [x] using (tendsto_const_nhds (x := b)).sub
      (tendsto_const_nhds.div_atTop (a := p.2) tendsto_id)
  have hgt : Tendsto (fun t => g (x t)) atTop (𝓝 (g b)) :=
    hgc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hxt, by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact sub_le_self _ (div_nonneg hy ht.le)⟩)
  have hqt : Tendsto q atTop (𝓝 0) := by
    simpa only [q, firstScale, L, l, neg_mul, mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 + b / l) L hL).const_mul θ
  have hqpos : ∀ᶠ t in atTop, 0 < q t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact mul_pos hθ (mul_pos (rpow_pos_of_pos ht _) (exp_pos _))
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa [D] using ((hqt.neg.rexp).const_sub 1)
  have hquot : Tendsto (fun t => D t / q t) atTop (𝓝 1) := by
    have hderiv : HasDerivAt (fun u : ℝ => 1 - exp (-u)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1
    have hlimit : Tendsto (fun u : ℝ => (1 - exp (-u)) / u) (𝓝[>] 0) (𝓝 1) := by
      simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hderiv.tendsto_slope_zero_right
    exact hlimit.comp (tendsto_nhdsWithin_iff.mpr ⟨hqt, hqpos⟩)
  have hqE : Tendsto (fun t => q t * E t) atTop (𝓝 W) := by
    have h := (((hst.const_sub 1).const_mul p.2).const_sub (-(L * p.1))).rexp.const_mul θ
    simp only [sub_zero, mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change θ * exp (-(L * p.1) - p.2 * (1 - s t / t)) = θ * firstScale a d b t * E t
    rw [mul_assoc, scale_mul_growth hl ht]
  have hED : Tendsto (fun t => E t * D t) atTop (𝓝 W) := by
    refine (show Tendsto (fun t => q t * E t * (D t / q t)) atTop (𝓝 W) by
      simpa only [mul_one] using hqE.mul hquot).congr' ?_
    filter_upwards [hqpos] with t ht
    field_simp [ht.ne']
  have hB : Tendsto (fun t => (a + x t) / (a + x t - d)) atTop (𝓝 ((a + b) / L)) := by
    have hn := hxt.const_add a
    have hne : a + b - d ≠ 0 := by linarith
    have hh := hn.div (hn.sub_const d) hne
    change Tendsto (fun t => (a + x t) / (a + x t - d)) atTop (𝓝 ((a + b) / (a + b - d))) at hh
    rwa [show a + b - d = L by dsimp [L, l]; ring] at hh
  have hden : Tendsto (fun t => 1 + (a + x t) / (a + x t - d) * (E t * D t - D t))
      atTop (𝓝 (1 + (a + b) / L * W)) := by
    simpa only [sub_zero] using (hB.mul (hED.sub hD)).const_add 1
  have hW : 0 < W := mul_pos hθ (exp_pos _)
  have hab : 0 < a + b := add_pos (hd.trans_lt hda) hb
  have hden₀ : 1 + (a + b) / L * W ≠ 0 := by positivity
  have h := ((hED.div hden hden₀).mul_const (exp (l * p.1))).mul hgt
  change Tendsto (fun t => centeredKernel a d b θ g t p) atTop
    (𝓝 (exp (l * p.1) * g b * (W / (1 + (a + b) / L * W))))
  rw [mul_right_comm, mul_comm (exp (l * p.1))]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_log_atTop.atTop_div_const hl).eventually_ge_atTop (-p.1),
    hst.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    (tendsto_id.const_mul_atTop hb).eventually_ge_atTop p.2] with t ht hc hs hy'
  have hp : p.1 ∈ Icc (-c t) (t - c t) ∧ p.2 ≤ b * t := by
    have hs' := (div_lt_iff₀ ht).mp hs
    change -p.1 ≤ c t at hc
    change s t < 1 * t at hs'
    exact ⟨⟨by linarith, by dsimp [s] at hs'; linarith⟩, hy'⟩
  unfold centeredKernel
  rw [ite_eq_left hp]
  change E t * D t / _ * exp (l * p.1) * g (x t) =
    exp (l * p.1) * g (x t) * cloneDeficit (a + x t) d (t - s t) (q t)
  rw [cloneDeficit]
  change E t * D t / (1 + (a + x t) / (a + x t - d) * (E t * D t - D t)) *
    exp (l * p.1) * g (x t) = exp (l * p.1) * g (x t) *
      (E t * D t / (1 + (a + x t) / (a + x t - d) * (E t - 1) * D t))
  rw [mul_assoc ((a + x t) / (a + x t - d)), sub_mul (E t), one_mul]
  ring

private lemma intervalIntegral_fitness_subst (f : ℝ → ℝ) (b : ℝ) {t : ℝ} (ht : t ≠ 0) :
    (∫ x in (0 : ℝ)..b, f x) = t⁻¹ * ∫ y in (0 : ℝ)..b * t, f (b - y / t) := by
  have h := (intervalIntegral.integral_comp_sub_div f (a := 0) (b := b * t) ht b).symm
  simp only [smul_eq_mul, mul_div_cancel_right₀ _ ht, sub_self, zero_div, sub_zero] at h
  rw [← h, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]

private lemma integral_centeredKernel {a d b θ t : ℝ} {g : ℝ → ℝ} (hda : d < a)
    (hb : 0 ≤ b) (ht : 0 < t)
    (hint : Integrable (centeredKernel a d b θ g t)
      (volume.prod (volume.restrict (Ioi (0 : ℝ))))) :
    (∫ p, centeredKernel a d b θ g t p ∂(volume.prod (volume.restrict (Ioi (0 : ℝ))))) =
      ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..b,
        exp ((a - d) * s) * g x * cloneDeficit (a + x) d (t - s) (θ * firstScale a d b t) := by
  let c := log t / (a - d)
  let F (s x : ℝ) := exp ((a - d) * s) * g x *
    cloneDeficit (a + x) d (t - s) (θ * firstScale a d b t)
  rw [integral_prod _ hint]
  change (∫ r, ∫ y in Ioi (0 : ℝ), centeredKernel a d b θ g t (r, y)) =
    ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..b, F s x
  have he (r : ℝ) : exp ((a - d) * (r + c)) = t * exp ((a - d) * r) := by
    rw [mul_add, show (a - d) * c = log t by dsimp [c]; field_simp [(sub_pos.mpr hda).ne'],
      exp_add, exp_log ht, mul_comm]
  have hinner (r : ℝ) :
      (∫ y in Ioi (0 : ℝ), centeredKernel a d b θ g t (r, y)) =
        (Icc (-c) (t - c)).indicator (fun r => ∫ x in (0 : ℝ)..b, F (r + c) x) r := by
    by_cases hr : r ∈ Icc (-c) (t - c)
    · rw [Set.indicator_of_mem hr, intervalIntegral_fitness_subst _ b ht.ne']
      have hs : ∀ y : ℝ, centeredKernel a d b θ g t (r, y) =
          (Iic (b * t)).indicator (fun y => t⁻¹ * F (r + c) (b - y / t)) y := by
        intro y
        by_cases hy : y ≤ b * t
        · rw [Set.indicator_of_mem (show y ∈ Iic (b * t) from hy)]
          unfold centeredKernel F
          rw [ite_eq_left (And.intro hr hy), he]
          change exp ((a - d) * r) * g (b - y / t) *
            cloneDeficit (a + (b - y / t)) d (t - (r + c)) (θ * firstScale a d b t) =
            t⁻¹ * (t * exp ((a - d) * r) * g (b - y / t) *
              cloneDeficit (a + (b - y / t)) d (t - (r + c)) (θ * firstScale a d b t))
          simp only [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
        · rw [Set.indicator_of_notMem (show y ∉ Iic (b * t) from hy)]
          exact ite_eq_right (fun h => hy h.2)
      simp_rw [hs]
      rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        show Iic (b * t) ∩ Ioi (0 : ℝ) = Ioc 0 (b * t) by ext y; simp [and_comm],
        integral_const_mul]
      rw [intervalIntegral.integral_of_le (mul_nonneg hb ht.le)]
    · rw [Set.indicator_of_notMem hr]
      have hz (y : ℝ) : centeredKernel a d b θ g t (r, y) = 0 :=
        ite_eq_right (fun h => hr h.1)
      simp_rw [hz, integral_zero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show -c ≤ t - c by linarith)]
  have h := intervalIntegral.integral_comp_add_right (fun s => ∫ x in (0 : ℝ)..b, F s x)
    (a := -c) (b := t - c) c
  simpa using h

/-! ### Evaluation of the limiting integral -/

private lemma integral_beta_ratio {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ∫ z in Ioi (0 : ℝ), z ^ (-α) / (1 + z) = Gamma α * Gamma (1 - α) := by
  let f (x : ℝ) := x / (1 - x)
  have hderiv (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt f ((1 - x)⁻¹ ^ 2) (Ioo 0 1) x := by
    have hn := (sub_pos.mpr hx.2).ne'
    have h := (hasDerivAt_id x).div ((hasDerivAt_id x).const_sub 1) hn
    apply HasDerivAt.hasDerivWithinAt
    change HasDerivAt f ((1 * (1 - x) - x * -1) / (1 - x) ^ 2) x at h
    convert h using 1
    rw [inv_pow]
    field_simp
    ring
  have hinj : InjOn f (Ioo (0 : ℝ) 1) := by
    intro x hx y hy h
    have hxy := (div_eq_div_iff (sub_pos.mpr hx.2).ne' (sub_pos.mpr hy.2).ne').mp h
    linarith
  have himage : f '' Ioo (0 : ℝ) 1 = Ioi 0 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact div_pos hx.1 (sub_pos.mpr hx.2)
    · intro hz
      have hz' : 0 < z := hz
      have h1 : 0 < 1 + z := by linarith
      have hx : z / (1 + z) ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos hz' h1, (div_lt_one h1).mpr (by linarith)⟩
      refine ⟨z / (1 + z), hx, ?_⟩
      have he : 1 - z / (1 + z) = (1 + z)⁻¹ := by field_simp; ring
      change z / (1 + z) / (1 - z / (1 + z)) = z
      rw [he, div_inv_eq_mul, div_mul_cancel₀ _ h1.ne']
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  have heq : ∀ x ∈ Ioo (0 : ℝ) 1,
      |(1 - x)⁻¹ ^ 2| • (f x ^ (-α) / (1 + f x)) = x ^ (-α) * (1 - x) ^ (α - 1) := by
    intro x hx
    have h1 := sub_pos.mpr hx.2
    have hsum : 1 + f x = (1 - x)⁻¹ := by dsimp [f]; field_simp; ring
    rw [abs_of_nonneg (sq_nonneg _), smul_eq_mul, hsum, div_inv_eq_mul]
    unfold f
    rw [Real.div_rpow hx.1.le h1.le, rpow_neg h1.le, Real.rpow_sub h1, Real.rpow_one]
    field_simp [h1.ne', (rpow_pos_of_pos h1 α).ne']
  rw [setIntegral_congr_fun measurableSet_Ioo heq]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_mul, ← Complex.Gamma_ofReal,
    ← Complex.Gamma_ofReal, Complex.ofReal_sub, Complex.ofReal_one, mul_comm]
  have hβ := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := 1 - (α : ℂ)) (t := (α : ℂ)) (by simpa using sub_pos.mpr hα₁) (by simpa using hα)
  rw [show 1 - (α : ℂ) + α = 1 by ring, Complex.Gamma_one, one_mul, Complex.betaIntegral] at hβ
  rw [hβ, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  change ((x ^ (-α) * (1 - x) ^ (α - 1) : ℝ) : ℂ) =
    (x : ℂ) ^ (1 - (α : ℂ) - 1) * (1 - (x : ℂ)) ^ ((α : ℂ) - 1)
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le, Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
  push_cast
  congr 2
  ring

private lemma integral_clone_limit_time {l L k z : ℝ}
    (hl : 0 < l) (hα₁ : l < L) (hk : 0 < k) (hz : 0 < z) :
    ∫ r : ℝ, exp (l * r) * (z * exp (-(L * r)) / (1 + k * (z * exp (-(L * r))))) =
      (k * z) ^ (l / L) / (L * k) * (Gamma (l / L) * Gamma (1 - l / L)) := by
  have hL := hl.trans hα₁
  set α := l / L
  have hα : 0 < α := div_pos hl hL
  have hα₁' : α < 1 := (div_lt_one hL).mpr hα₁
  let C := k * z
  have hC : 0 < C := mul_pos hk hz
  let f (r : ℝ) := C * exp (-(L * r))
  have hf₀ (r : ℝ) : 0 < f r := mul_pos hC (exp_pos _)
  have hf' (r : ℝ) : HasDerivAt f (-L * f r) r := by
    have h := ((((hasDerivAt_id r).const_mul L).neg).exp).const_mul C
    change HasDerivAt f (C * (exp (-(L * r)) * -(L * 1))) r at h
    convert h using 1
    dsimp [f]
    ring
  have hf : Function.Injective f := by
    intro r s hrs
    have he := exp_injective (mul_left_cancel₀ hC.ne' hrs)
    exact mul_left_cancel₀ hL.ne' (neg_injective he)
  have hrange : f '' univ = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨r, _, rfl⟩
      exact hf₀ r
    · intro hx
      refine ⟨-(log (x / C) / L), mem_univ _, ?_⟩
      have harg : -(L * -(log (x / C) / L)) = log (x / C) := by field_simp
      change C * exp (-(L * -(log (x / C) / L))) = x
      rw [harg, exp_log (div_pos hx hC)]
      field_simp
  have hsubst := integral_image_eq_integral_abs_deriv_smul (s := univ) MeasurableSet.univ
    (fun r _ => (hf' r).hasDerivWithinAt) hf.injOn (fun x => x ^ (-α) / (1 + x))
  rw [hrange, Measure.restrict_univ, integral_beta_ratio hα hα₁'] at hsubst
  rw [hsubst, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun r => ?_
  have hpower : exp (l * r) = C ^ α * f r ^ (-α) := by
    have he : -(L * r) * -α = l * r := by dsimp [α]; field_simp
    change exp (l * r) = C ^ α * (C * exp (-(L * r))) ^ (-α)
    rw [Real.mul_rpow hC.le (exp_pos _).le, ← exp_mul, he, ← mul_assoc,
      ← Real.rpow_add hC, add_neg_cancel, Real.rpow_zero, one_mul]
  have hcoef : |(-L) * f r| = L * f r := by
    rw [neg_mul, abs_neg, abs_of_pos (mul_pos hL (hf₀ r))]
  have hval : f r = k * (z * exp (-(L * r))) := by dsimp [f, C]; ring
  change exp (l * r) * (z * exp (-(L * r)) / (1 + k * (z * exp (-(L * r))))) =
    C ^ α / (L * k) * (|-L * f r| • (f r ^ (-α) / (1 + f r)))
  rw [hpower, hcoef, smul_eq_mul, hval]
  field_simp [hk.ne', hL.ne']

private lemma integral_limitingKernel {a d b θ gb : ℝ}
    (hd : 0 ≤ d) (hda : d < a) (hb : 0 < b) (hθ : 0 < θ)
    (hint : Integrable (limitingKernel a d b θ gb)
      (volume.prod (volume.restrict (Ioi (0 : ℝ))))) :
    (∫ p, limitingKernel a d b θ gb p ∂(volume.prod (volume.restrict (Ioi (0 : ℝ))))) =
      θ ^ ((a - d) / (a - d + b)) * firstConst gb a (a - d) b := by
  set l := a - d
  set L := l + b
  set k := (a + b) / L
  set α := l / L
  have hl : 0 < l := sub_pos.mpr hda
  have hL : 0 < L := add_pos hl hb
  have hα : 0 < α := div_pos hl hL
  have ha : 0 < a := hd.trans_lt hda
  have hk : 0 < k := by unfold k; positivity
  rw [integral_prod_symm _ hint]
  have hy (y : ℝ) :
      (∫ r : ℝ, limitingKernel a d b θ gb (r, y)) =
        (gb * (k * θ) ^ α / (L * k) * (Gamma α * Gamma (1 - α))) * exp (-α * y) := by
    let z := θ * exp (-y)
    have hz : 0 < z := mul_pos hθ (exp_pos _)
    calc
      _ = gb * ∫ r : ℝ, exp (l * r) *
          (z * exp (-(L * r)) / (1 + k * (z * exp (-(L * r))))) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        refine Eventually.of_forall fun r => ?_
        let w := θ * exp (-(L * r) - y)
        change exp (l * r) * gb * (w / (1 + k * w)) =
          gb * (exp (l * r) * (z * exp (-(L * r)) / (1 + k * (z * exp (-(L * r))))))
        have hw : w = z * exp (-(L * r)) := by
          dsimp [w, z]
          rw [sub_eq_add_neg, exp_add]
          ring
        rw [hw]
        ring
      _ = _ := by
        rw [integral_clone_limit_time hl (lt_add_of_pos_right l hb) hk hz]
        change gb * ((k * (θ * exp (-y))) ^ α / (L * k) *
          (Gamma α * Gamma (1 - α))) = _
        rw [← mul_assoc k, Real.mul_rpow (mul_nonneg hk.le hθ.le) (exp_pos _).le, ← exp_mul]
        rw [show -y * α = -α * y by ring]
        ring
  simp_rw [hy]
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hα), mul_zero, exp_zero]
  unfold firstConst
  change _ = θ ^ α * (gb / l * k ^ (-b / L) * Gamma α * Gamma (1 - α))
  rw [Real.mul_rpow hk.le hθ.le, show -b / L = α - 1 by dsimp [α, L]; field_simp; ring,
    Real.rpow_sub hk, Real.rpow_one]
  dsimp [α]
  field_simp [hL.ne', hl.ne', hk.ne']

private lemma integrable_exp_neg_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => exp (-c * |x|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · apply (integrableOn_exp_mul_Iic hc 0).congr_fun _ measurableSet_Iic
    intro x hx
    change exp (c * x) = exp (-c * |x|)
    rw [abs_of_nonpos hx, mul_neg, neg_mul, neg_neg]
  · apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0).congr_fun _ measurableSet_Ioi
    intro x hx
    change exp (-c * x) = exp (-c * |x|)
    rw [abs_of_pos hx]

private lemma tendsto_clone_integral {a d b θ G : ℝ} {g : ℝ → ℝ} (hd : 0 ≤ d)
    (hda : d < a) (hb : 0 < b) (hθ : 0 < θ) (hgm : Measurable g)
    (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G) (hgc : ContinuousWithinAt g (Iic b) b) :
    Tendsto (fun t : ℝ => ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..b,
      exp ((a - d) * s) * g x * cloneDeficit (a + x) d (t - s) (θ * firstScale a d b t))
      atTop (𝓝 (θ ^ ((a - d) / (a - d + b)) * firstConst (g b) a (a - d) b)) := by
  let μ : Measure (ℝ × ℝ) := volume.prod (volume.restrict (Ioi (0 : ℝ)))
  set κ := min (a - d) b / 2
  set δ := min ((a - d) / (2 * (a - d + b)) / 2) (1 / 8 : ℝ)
  let M (p : ℝ × ℝ) := G * max 1 θ * exp (-κ * |p.1|) * exp (-δ * p.2)
  have hl := sub_pos.mpr hda
  have hκ : 0 < κ := by positivity
  have hδ : 0 < δ := by positivity
  have hMi : Integrable M μ :=
    ((integrable_exp_neg_abs hκ).const_mul _).mul_prod
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ) 0)
  have hy : ∀ᵐ p : ℝ × ℝ ∂μ, 0 ≤ p.2 := by
    have hm : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2} := measurableSet_Ici.preimage measurable_snd
    refine (Measure.ae_prod_iff_ae_ae hm).mpr ?_
    exact Eventually.of_forall fun _ =>
      (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))).mono fun _ hx => hx.le
  have hc : ∀ᶠ t : ℝ in atTop, 0 < t ∧ log t / (a - d) ≤ t / 4 := by
    have h := (tendsto_center_div_time (a - d) 0).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
    filter_upwards [eventually_gt_atTop 0, h] with t ht h'
    have hh := (div_lt_iff₀ ht).mp (show (0 + log t / (a - d)) / t < 1 / 4 from h')
    exact ⟨ht, by linarith⟩
  have hmeas (t : ℝ) : AEStronglyMeasurable (centeredKernel a d b θ g t) μ :=
    (measurable_centeredKernel a d b θ t hgm).aestronglyMeasurable
  have hbound (t : ℝ) (ht : 0 < t) (ht' : log t / (a - d) ≤ t / 4) :
      ∀ᵐ p ∂μ, ‖centeredKernel a d b θ g t p‖ ≤ M p :=
    hy.mono fun p hp => centeredKernel_bound hd hda hb hθ ht hg ht' p hp
  have hpt : ∀ᵐ p ∂μ, Tendsto (fun t => centeredKernel a d b θ g t p) atTop
      (𝓝 (limitingKernel a d b θ (g b) p)) :=
    hy.mono fun p hp => tendsto_centeredKernel hd hda hb hθ hgc p hp
  have hlim := tendsto_integral_filter_of_dominated_convergence M
    (Eventually.of_forall hmeas) (hc.mono fun t ht => hbound t ht.1 ht.2) hMi hpt
  have hlimi : Integrable (limitingKernel a d b θ (g b)) μ := by
    have hm : Measurable (limitingKernel a d b θ (g b)) := by
      unfold limitingKernel
      fun_prop
    refine hMi.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hy, hpt] with p hp hpt'
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hpt')
      (hc.mono fun t ht => centeredKernel_bound hd hda hb hθ ht.1 hg ht.2 p hp)
  rw [integral_limitingKernel hd hda hb hθ hlimi] at hlim
  refine hlim.congr' ?_
  filter_upwards [hc] with t ht
  exact integral_centeredKernel hda hb.le ht.1 (hMi.mono' (hmeas t) (hbound t ht.1 ht.2))

/-! ### Weak convergence and uniqueness from the Laplace transform

The map $x \mapsto e^{-x}$ sends nonnegative sizes to the unit interval. The Laplace transforms
give the moments there, and continuity at Laplace parameter zero excludes mass at the endpoint
representing infinity.
-/

private noncomputable def laplaceEncode (x : ℝ) : unitInterval :=
  ⟨exp (-(max 0 x)), ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))⟩⟩

private noncomputable def laplaceDecode (x : unitInterval) : ℝ := -log (x : ℝ)

private lemma continuous_laplaceEncode : Continuous laplaceEncode := by
  unfold laplaceEncode
  fun_prop

private lemma measurable_laplaceDecode : Measurable laplaceDecode := by
  unfold laplaceDecode
  fun_prop

private lemma laplaceDecode_encode {x : ℝ} (hx : 0 ≤ x) :
    laplaceDecode (laplaceEncode x) = x := by
  simp [laplaceDecode, laplaceEncode, max_eq_right hx]

private lemma integral_encode_rpow (μ : ProbabilityMeasure ℝ)
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ y : unitInterval, (y : ℝ) ^ θ
      ∂((μ.map laplaceEncode : ProbabilityMeasure unitInterval) : Measure unitInterval) =
      ∫ x, exp (-(θ * x)) ∂(μ : Measure ℝ) := by
  have hm : AEStronglyMeasurable (fun y : unitInterval => (y : ℝ) ^ θ)
      ((μ : Measure ℝ).map laplaceEncode) :=
    ((continuous_rpow_const hθ).comp continuous_subtype_val).aestronglyMeasurable
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map continuous_laplaceEncode.measurable.aemeasurable hm]
  apply integral_congr_ae
  filter_upwards [hμ] with x hx
  change exp (-(max 0 x)) ^ θ = exp (-(θ * x))
  rw [max_eq_right hx, ← exp_mul]
  congr 1
  ring

private lemma map_decode_encode (μ : ProbabilityMeasure ℝ)
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x) :
    (μ.map laplaceEncode).map laplaceDecode = μ := by
  apply Subtype.ext
  change ((μ : Measure ℝ).map laplaceEncode).map laplaceDecode = μ.toMeasure
  rw [Measure.map_map measurable_laplaceDecode continuous_laplaceEncode.measurable]
  calc
    _ = μ.toMeasure.map id := Measure.map_congr (hμ.mono fun _ hx => laplaceDecode_encode hx)
    _ = _ := Measure.map_id

private lemma probability_eq_of_unitInterval_moments {μ ν : ProbabilityMeasure unitInterval}
    (h : ∀ n : ℕ, ∫ x : unitInterval, (x : ℝ) ^ n ∂(μ : Measure unitInterval) =
      ∫ x : unitInterval, (x : ℝ) ^ n ∂(ν : Measure unitInterval)) : μ = ν := by
  let A := polynomialFunctions (Icc (0 : ℝ) 1)
  let S : Set C(unitInterval, ℝ) := {f |
    ∫ x, f x ∂(μ : Measure unitInterval) = ∫ x, f x ∂(ν : Measure unitInterval)}
  have hcont (P : ProbabilityMeasure unitInterval) :
      Continuous (fun f : C(unitInterval, ℝ) => ∫ x, f x ∂(P : Measure unitInterval)) := by
    apply (LipschitzWith.of_dist_le_mul (K := 1) (fun f g => ?_)).continuous
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, ← Real.norm_eq_abs]
    have hi (F : C(unitInterval, ℝ)) : Integrable F (P : Measure unitInterval) :=
      F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
    rw [← integral_sub (hi f) (hi g), dist_eq_norm]
    have hh := norm_integral_le_of_norm_le_const (μ := (P : Measure unitInterval))
      (Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm (f - g) x)
    simpa only [ContinuousMap.sub_apply, probReal_univ, mul_one] using hh
  have hclosed : IsClosed S := isClosed_eq (hcont μ) (hcont ν)
  have hpolynomial : (A : Set C(unitInterval, ℝ)) ⊆ S := by
    intro f hf
    change f ∈ (polynomialFunctions (Icc (0 : ℝ) 1) : Set C(unitInterval, ℝ)) at hf
    rw [polynomialFunctions_coe] at hf
    obtain ⟨p, rfl⟩ := hf
    change ∫ x : unitInterval, p.eval (x : ℝ) ∂(μ : Measure unitInterval) =
      ∫ x : unitInterval, p.eval (x : ℝ) ∂(ν : Measure unitInterval)
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have hi (P : ProbabilityMeasure unitInterval) (r : Polynomial ℝ) :
          Integrable (fun x : unitInterval => r.eval (x : ℝ)) (P : Measure unitInterval) :=
        (r.toContinuousMapOn (Icc (0 : ℝ) 1)).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simp only [Polynomial.eval_add, integral_add (hi _ p) (hi _ q), hp, hq]
    | monomial n c =>
      simp only [Polynomial.eval_monomial, integral_const_mul, h n]
  have hall (f : C(unitInterval, ℝ)) : f ∈ S :=
    closure_minimal hpolynomial hclosed
      (show f ∈ closure (A : Set C(unitInterval, ℝ)) by
        rw [← Subalgebra.topologicalClosure_coe, polynomialFunctions.topologicalClosure]
        trivial)
  have he : (μ : Measure unitInterval) = (ν : Measure unitInterval) :=
    MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure (fun f => hall f.toContinuousMap)
  exact Subtype.ext he

private lemma probability_eq_of_laplace {μ ν : ProbabilityMeasure ℝ}
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x) (hν : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x)
    (h : ∀ θ : ℝ, 0 ≤ θ → ∫ x, exp (-(θ * x)) ∂(μ : Measure ℝ) =
      ∫ x, exp (-(θ * x)) ∂(ν : Measure ℝ)) : μ = ν := by
  rw [← map_decode_encode μ hμ, ← map_decode_encode ν hν]
  congr 1
  apply probability_eq_of_unitInterval_moments
  intro n
  simpa only [Real.rpow_natCast] using
    (integral_encode_rpow μ hμ (Nat.cast_nonneg n)).trans ((h n (Nat.cast_nonneg n)).trans
      (integral_encode_rpow ν hν (Nat.cast_nonneg n)).symm)

private lemma unitInterval_zero_mass {P : ProbabilityMeasure unitInterval} {α C : ℝ}
    (hα : 0 < α) (h : ∀ θ : ℝ, 0 < θ →
      ∫ x : unitInterval, (x : ℝ) ^ θ ∂(P : Measure unitInterval) = exp (-(C * θ ^ α))) :
    (P : Measure unitInterval) {0} = 0 := by
  let p := (P : Measure unitInterval)
  let f (n : ℕ) (x : unitInterval) := (x : ℝ) ^ (1 / ((n : ℝ) + 1))
  let I := ({0}ᶜ : Set unitInterval).indicator (fun _ => (1 : ℝ))
  have hθ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    rw [show (fun n : ℕ => 1 / ((n : ℝ) + 1)) = fun n : ℕ => ((n : ℝ) + 1)⁻¹ by
      funext n; rw [one_div]]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hn (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hlim : Tendsto (fun n => ∫ x, f n x ∂p) atTop (𝓝 (∫ x, I x ∂p)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · intro n
      exact ((continuous_rpow_const (hn n).le).comp continuous_subtype_val).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      refine Eventually.of_forall fun x => ?_
      change ‖(x : ℝ) ^ (1 / ((n : ℝ) + 1))‖ ≤ 1
      rw [Real.norm_of_nonneg (rpow_nonneg x.2.1 _)]
      exact Real.rpow_le_one x.2.1 x.2.2 (hn n).le
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x = 0
      · subst x
        have hzero (n : ℕ) : f n 0 = 0 := Real.zero_rpow (hn n).ne'
        rw [show I 0 = 0 from Set.indicator_of_notMem (by simp) _]
        simp only [hzero]
        exact tendsto_const_nhds
      · have hx' : (x : ℝ) ≠ 0 := fun h => hx (Subtype.ext h)
        have hx'' : x ∈ ({0}ᶜ : Set unitInterval) := hx
        rw [show I x = 1 from Set.indicator_of_mem hx'' _]
        have hc : Tendsto (fun n : ℕ => (x : ℝ) ^ (1 / ((n : ℝ) + 1))) atTop
            (𝓝 ((x : ℝ) ^ (0 : ℝ))) :=
          ((continuous_const_rpow hx').tendsto 0).comp hθ
        simpa only [f, Real.rpow_zero] using hc
  have hs : Tendsto (fun n => ∫ x, f n x ∂p) atTop (𝓝 1) := by
    have hθ' := ((continuous_rpow_const hα.le).tendsto 0).comp hθ
    have h0 : (0 : ℝ) ^ α = 0 := Real.zero_rpow hα.ne'
    rw [h0] at hθ'
    have h' := (hθ'.const_mul C).neg.rexp
    have h'': Tendsto (fun n : ℕ => exp (-(C * (1 / ((n : ℝ) + 1)) ^ α)))
        atTop (𝓝 1) := by simpa only [Function.comp_apply, mul_zero, neg_zero, exp_zero] using h'
    exact h''.congr fun n => (h _ (hn n)).symm
  have hI : (∫ x, I x ∂p) = 1 := tendsto_nhds_unique hlim hs
  rw [show I = ({0}ᶜ : Set unitInterval).indicator (fun _ => (1 : ℝ)) from rfl,
    integral_indicator (measurableSet_singleton _).compl, setIntegral_const, smul_eq_mul,
    mul_one, probReal_compl_eq_one_sub (measurableSet_singleton _)] at hI
  have hz : p.real {0} = 0 := by linarith
  simpa [Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top p _] using hz

private lemma tendsto_decode {ν : ℝ → ProbabilityMeasure unitInterval}
    {P : ProbabilityMeasure unitInterval} (hν : Tendsto ν atTop (𝓝 P))
    (hP : (P : Measure unitInterval) {0} = 0) :
    Tendsto (fun t => (ν t).map laplaceDecode) atTop (𝓝 (P.map laplaceDecode)) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  let A := laplaceDecode ⁻¹' F
  rw [P.map_apply' measurable_laplaceDecode.aemeasurable hF.measurableSet]
  have hA (y : unitInterval) (hy : y ∈ closure A) (hy₀ : y ≠ 0) : y ∈ A := by
    have hy' : (y : ℝ) ≠ 0 := fun h => hy₀ (Subtype.ext h)
    have hc : ContinuousAt laplaceDecode y :=
      ((continuousAt_log hy').comp continuous_subtype_val.continuousAt).neg
    have hm := closure_mono (image_preimage_subset laplaceDecode F) (mem_closure_image hc hy)
    rwa [hF.closure_eq] at hm
  have hsub : closure A ⊆ A ∪ {0} := by
    intro y hy
    by_cases hy₀ : y = 0
    · exact Or.inr hy₀
    · exact Or.inl (hA y hy hy₀)
  calc
    _ ≤ atTop.limsup (fun t : ℝ => (ν t : Measure unitInterval) (closure A)) := by
      refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
      refine Eventually.of_forall fun t => ?_
      rw [(ν t).map_apply' measurable_laplaceDecode.aemeasurable hF.measurableSet]
      exact measure_mono subset_closure
    _ ≤ (P : Measure unitInterval) (closure A) :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν isClosed_closure
    _ ≤ (P : Measure unitInterval) A :=
      (measure_mono hsub).trans ((measure_union_le A {0}).trans (by rw [hP, add_zero]))

private lemma exists_limit_of_laplace {μ : ℝ → ProbabilityMeasure ℝ} {α C : ℝ}
    (hα : 0 < α) (hμ : ∀ t, ∀ᵐ x ∂(μ t : Measure ℝ), 0 ≤ x)
    (h : ∀ θ : ℝ, 0 ≤ θ → Tendsto
      (fun t => ∫ x, exp (-(θ * x)) ∂(μ t : Measure ℝ)) atTop (𝓝 (exp (-(C * θ ^ α))))) :
    ∃ P : ProbabilityMeasure ℝ, (∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x) ∧
      (∀ θ : ℝ, 0 ≤ θ → ∫ x, exp (-(θ * x)) ∂(P : Measure ℝ) = exp (-(C * θ ^ α))) ∧
      Tendsto μ atTop (𝓝 P) := by
  let ν (t : ℝ) := (μ t).map laplaceEncode
  let l := Filter.map ν atTop
  have : NeBot l := Filter.map_neBot
  have hcluster (P : ProbabilityMeasure unitInterval) (hP : ClusterPt P l)
      (θ : ℝ) (hθ : 0 ≤ θ) :
      ∫ x : unitInterval, (x : ℝ) ^ θ ∂(P : Measure unitInterval) =
        exp (-(C * θ ^ α)) := by
    let f (Q : ProbabilityMeasure unitInterval) :=
      ∫ x : unitInterval, (x : ℝ) ^ θ ∂(Q : Measure unitInterval)
    have hc : Continuous f :=
      ProbabilityMeasure.continuous_integral_continuousMap
        (⟨_, (continuous_rpow_const hθ).comp continuous_subtype_val⟩ : C(unitInterval, ℝ))
    have hf : Tendsto f l (𝓝 (exp (-(C * θ ^ α)))) := by
      rw [tendsto_map'_iff]
      refine (h θ hθ).congr fun t => ?_
      exact (integral_encode_rpow (μ t) (hμ t) hθ).symm
    have : NeBot (𝓝 P ⊓ l) := hP
    exact tendsto_nhds_unique (hc.continuousAt.mono_left inf_le_left) (hf.mono_left inf_le_right)
  obtain ⟨P, hP⟩ := exists_clusterPt_of_compactSpace l
  have hν : Tendsto ν atTop (𝓝 P) := le_nhds_of_unique_clusterPt fun Q hQ => by
    apply probability_eq_of_unitInterval_moments
    intro n
    simpa only [Real.rpow_natCast] using
      (hcluster Q hQ n (Nat.cast_nonneg n)).trans (hcluster P hP n (Nat.cast_nonneg n)).symm
  have hP₀ := unitInterval_zero_mass hα (fun θ hθ => hcluster P hP θ hθ.le)
  have hsupp : ∀ᵐ x ∂(P.map laplaceDecode : Measure ℝ), 0 ≤ x := by
    rw [ProbabilityMeasure.toMeasure_map, ae_map_iff measurable_laplaceDecode.aemeasurable
      measurableSet_Ici]
    exact Eventually.of_forall fun x => neg_nonneg.mpr (log_nonpos x.2.1 x.2.2)
  refine ⟨P.map laplaceDecode, hsupp, fun θ hθ => ?_, ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map, integral_map measurable_laplaceDecode.aemeasurable
      (by fun_prop : AEStronglyMeasurable _ _), ← hcluster P hP θ hθ]
    apply integral_congr_ae
    have hn : ∀ᵐ x ∂(P : Measure unitInterval), x ≠ 0 := by simpa [ae_iff] using hP₀
    filter_upwards [hn] with x hx
    have hx' : (0 : ℝ) < x := lt_of_le_of_ne x.2.1 (Ne.symm fun he => hx (Subtype.ext he))
    rw [Real.rpow_def_of_pos hx']
    unfold laplaceDecode
    congr 1
    ring
  · exact (tendsto_decode hν hP₀).congr fun t => map_decode_encode (μ t) (hμ t)

/-! ### Stability and power-law tails -/

private lemma integrable_laplace (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun x => exp (-(θ * x))) μ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hμ] with x hx
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ hx))

private lemma ae_nonneg_convPow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (n : ℕ) : ∀ᵐ x ∂(μ.convPow n), 0 ≤ x := by
  induction n with
  | zero => simp [Measure.convPow_zero]
  | succ n ih =>
    rw [Measure.convPow_succ, Measure.conv]
    change ∀ᵐ x ∂((μ.convPow n).prod μ).map (fun p => p.1 + p.2), x ∈ Ici 0
    have hm : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
    refine (ae_map_iff hm.aemeasurable (p := fun x : ℝ => x ∈ Ici 0) measurableSet_Ici).mpr ?_
    refine (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.1 + p.2 ∈ Ici 0)
      (measurableSet_Ici.preimage hm)).mpr ?_
    exact ih.mono fun x hx => hμ.mono fun y hy => add_nonneg hx hy

private lemma stable_of_laplace (μ : ProbabilityMeasure ℝ) {α C : ℝ} (hα : 0 < α)
    (hα₂ : α ≤ 2) (hμ : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x)
    (h : ∀ θ : ℝ, 0 ≤ θ →
      ∫ x, exp (-(θ * x)) ∂(μ : Measure ℝ) = exp (-(C * θ ^ α))) :
    IsStable (μ : Measure ℝ) α := by
  refine ⟨inferInstance, hα, hα₂, fun n hn => ⟨0, ?_⟩⟩
  simp only [add_zero]
  let m := (μ : Measure ℝ)
  let k := (n : ℝ) ^ (1 / α)
  have hk : 0 < k := rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  let _ : IsProbabilityMeasure (m.convPow n) := Measure.isProbabilityMeasure_convPow n
  let P : ProbabilityMeasure ℝ := ⟨m.convPow n, inferInstance⟩
  let Q := μ.map (fun x => k * x)
  have hp : ∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x := ae_nonneg_convPow m hμ n
  have hq : ∀ᵐ x ∂(Q : Measure ℝ), 0 ≤ x := by
    change ∀ᵐ x ∂m.map (fun x => k * x), x ∈ Ici 0
    have hm : Measurable (fun x : ℝ => k * x) := by fun_prop
    exact (ae_map_iff hm.aemeasurable (p := fun x : ℝ => x ∈ Ici 0) measurableSet_Ici).mpr
      (hμ.mono fun _ hx => mul_nonneg hk.le hx)
  have hPQ := probability_eq_of_laplace hp hq (fun θ hθ => by
    have hm (x : ℝ) : 0 ≤ exp (-(θ * x)) := (exp_pos _).le
    have hlin := lintegral_convPow_mul m
      (f := fun x => ENNReal.ofReal (exp (-(θ * x)))) (by fun_prop) (by simp)
      (fun x y => by rw [mul_add, neg_add, exp_add, ENNReal.ofReal_mul (hm x)]) n
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_laplace (m.convPow n) (ae_nonneg_convPow m hμ n) hθ)
      (Eventually.of_forall hm), ← ofReal_integral_eq_lintegral_ofReal
        (integrable_laplace m hμ hθ) (Eventually.of_forall hm),
      ← ENNReal.ofReal_pow (integral_nonneg hm),
      ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hm) (pow_nonneg (integral_nonneg hm) _)] at hlin
    change (∫ x, exp (-(θ * x)) ∂(m.convPow n)) = _
    rw [hlin, h θ hθ, ← exp_nat_mul]
    change _ = ∫ x, exp (-(θ * x)) ∂(m.map (fun x => k * x))
    rw [integral_map (by fun_prop) (by fun_prop)]
    have he : (fun x : ℝ => exp (-(θ * (k * x)))) = fun x => exp (-((θ * k) * x)) := by
      funext x
      rw [mul_assoc]
    rw [he, h (θ * k) (mul_nonneg hθ hk.le), Real.mul_rpow hθ hk.le]
    have hpow : k ^ α = n := by
      rw [← Real.rpow_mul (Nat.cast_nonneg n),
        one_div_mul_cancel (ne_of_gt hα), Real.rpow_one]
    rw [hpow]
    congr 1
    ring)
  exact congrArg ProbabilityMeasure.toMeasure hPQ

private lemma exp_deficit_le {z : ℝ} : 1 - exp (-z) ≤ z := by
  linarith [Real.add_one_le_exp (-z)]

private lemma le_exp_deficit_of_le_one {z : ℝ} (hz : 0 ≤ z) (hz₁ : z ≤ 1) :
    z / 2 ≤ 1 - exp (-z) := by
  have h1 : 0 < 1 + z := by linarith
  have hi : exp (-z) ≤ 1 / (1 + z) := by
    rw [exp_neg, ← one_div]
    have he : 1 + z ≤ exp z := by simpa only [add_comm] using Real.add_one_le_exp z
    exact one_div_le_one_div_of_le h1 he
  have h := (le_div_iff₀ h1).mpr (show (z / 2) * (1 + z) ≤ z by
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hz₁)])
  have he : 1 - 1 / (1 + z) = z / (1 + z) := by field_simp; ring
  linarith

private lemma integral_deficit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {C α : ℝ} (hμ : ∀ᵐ x ∂μ, 0 ≤ x)
    (h : ∀ θ : ℝ, 0 ≤ θ → ∫ x, exp (-(θ * x)) ∂μ = exp (-(C * θ ^ α)))
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ x, 1 - exp (-(θ * x)) ∂μ = 1 - exp (-(C * θ ^ α)) := by
  rw [integral_sub (integrable_const _) (integrable_laplace μ hμ hθ), h θ hθ,
    integral_const, probReal_univ, one_smul]

private lemma tail_of_laplace (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {C α : ℝ} (hC : 0 < C) (hα : 0 < α) (hα₁ : α < 1) (hμ : ∀ᵐ x ∂μ, 0 ≤ x)
    (h : ∀ θ : ℝ, 0 ≤ θ → ∫ x, exp (-(θ * x)) ∂μ = exp (-(C * θ ^ α))) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ v in atTop,
      C₁ * v ^ (-α) ≤ μ.real (Ioi v) ∧ μ.real (Ioi v) ≤ C₂ * v ^ (-α) := by
  let ρ : ℝ := (1 / 8 : ℝ) ^ (1 / (1 - α))
  have hρ : 0 < ρ := rpow_pos_of_pos (by norm_num) _
  have hρ₁ : ρ ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have he : ρ = ρ ^ α * (1 / 8) := by
    have he' : ρ ^ (1 - α) = 1 / 8 := by
      dsimp [ρ]
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (sub_pos.mpr hα₁).ne', Real.rpow_one]
    rw [← he', ← Real.rpow_add hρ, show α + (1 - α) = 1 by ring, Real.rpow_one]
  refine ⟨C * ρ ^ α / 4, 2 * C, by positivity, by positivity, ?_⟩
  have hCv := ((tendsto_rpow_neg_atTop hα).const_mul C).eventually
    (gt_mem_nhds (show C * 0 < (1 : ℝ) by simp))
  filter_upwards [eventually_gt_atTop 0, hCv] with v hv hv'
  let ψ (q x : ℝ) := 1 - exp (-(q * x))
  have hvi : 0 ≤ 1 / v := by positivity
  have hρv : 0 ≤ ρ / v := by positivity
  have hp₁ : (1 / v) ^ α = v ^ (-α) := by
    rw [one_div, Real.inv_rpow hv.le, Real.rpow_neg hv.le]
  have hp₂ : (ρ / v) ^ α = ρ ^ α * v ^ (-α) := by
    rw [Real.div_rpow hρ.le hv.le, Real.rpow_neg hv.le, div_eq_mul_inv]
  have hψi (q : ℝ) (hq : 0 ≤ q) : Integrable (ψ q) μ :=
    (integrable_const _).sub (integrable_laplace μ hμ hq)
  have hu : (1 / 2 : ℝ) * μ.real (Ioi v) ≤ ∫ x, ψ (1 / v) x ∂μ := by
    have hh : Integrable ((Ioi v).indicator (fun _ => (1 / 2 : ℝ))) μ :=
      (integrable_const _).indicator measurableSet_Ioi
    have hc := integral_mono_ae hh (hψi _ hvi) (h := by
      filter_upwards [hμ] with x hx
      by_cases h'x : x ∈ Ioi v
      · rw [Set.indicator_of_mem h'x]
        have hvx : 1 ≤ (1 / v) * x := by
          rw [one_div, inv_mul_eq_div]
          exact (one_le_div hv).mpr h'x.le
        have hbound := exp_le_exp.mpr (neg_le_neg hvx)
        dsimp [ψ]
        linarith [le_exp_deficit_of_le_one (by norm_num : (0 : ℝ) ≤ 1) (le_refl 1)]
      · rw [Set.indicator_of_notMem h'x]
        exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hvi hx))))
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm] at hc
    exact hc
  have hl : (∫ x, ψ (ρ / v) x ∂μ) ≤
      μ.real (Ioi v) + 2 * ρ * ∫ x, ψ (1 / v) x ∂μ := by
    let I := (Ioi v).indicator (fun _ => (1 : ℝ))
    have hIi : Integrable I μ := (integrable_const _).indicator measurableSet_Ioi
    have hbound : ∀ᵐ x ∂μ, ψ (ρ / v) x ≤ I x + 2 * ρ * ψ (1 / v) x := by
      filter_upwards [hμ] with x hx
      change ψ (ρ / v) x ≤ (Ioi v).indicator (fun _ => (1 : ℝ)) x + 2 * ρ * ψ (1 / v) x
      by_cases h'x : x ∈ Ioi v
      · rw [Set.indicator_of_mem h'x]
        have h0 : 0 ≤ ψ (1 / v) x :=
          sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hvi hx)))
        have h1 : ψ (ρ / v) x ≤ 1 := sub_le_self _ (exp_pos _).le
        linarith [mul_nonneg (by positivity : 0 ≤ 2 * ρ) h0]
      · rw [Set.indicator_of_notMem h'x, zero_add]
        have hle : (1 / v) * x ≤ 1 := by
          rw [one_div, inv_mul_eq_div]
          exact (div_le_one hv).mpr (le_of_not_gt h'x)
        have hh := le_exp_deficit_of_le_one (mul_nonneg hvi hx) hle
        have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * ρ by positivity)
        have heq : (ρ / v) * x = 2 * ρ * ((1 / v) * x / 2) := by ring
        exact exp_deficit_le.trans (heq.trans_le hh')
    have hi := integral_mono_ae (hψi _ hρv) (hIi.add ((hψi _ hvi).const_mul _)) hbound
    change (∫ x, ψ (ρ / v) x ∂μ) ≤ ∫ x, I x + 2 * ρ * ψ (1 / v) x ∂μ at hi
    rw [integral_add hIi ((hψi _ hvi).const_mul _), integral_const_mul] at hi
    simpa [I, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul] using hi
  change (1 / 2 : ℝ) * μ.real (Ioi v) ≤ ∫ x, 1 - exp (-((1 / v) * x)) ∂μ at hu
  change (∫ x, 1 - exp (-((ρ / v) * x)) ∂μ) ≤
    μ.real (Ioi v) + 2 * ρ * ∫ x, 1 - exp (-((1 / v) * x)) ∂μ at hl
  rw [integral_deficit μ hμ h hvi, hp₁] at hu
  rw [integral_deficit μ hμ h hρv, integral_deficit μ hμ h hvi, hp₁, hp₂] at hl
  have hpos : 0 ≤ C * v ^ (-α) := by positivity
  have hsmall : C * (ρ ^ α * v ^ (-α)) ≤ 1 := by
    have hρ' : ρ ^ α ≤ 1 := Real.rpow_le_one hρ.le hρ₁ hα.le
    have hh := mul_le_mul_of_nonneg_right hρ' hpos
    nlinarith
  have hlow := le_exp_deficit_of_le_one (by positivity : 0 ≤ C * (ρ ^ α * v ^ (-α))) hsmall
  have hUp : 1 - exp (-(C * v ^ (-α))) ≤ C * v ^ (-α) := exp_deficit_le
  constructor
  · have hUp' := mul_le_mul_of_nonneg_left hUp (show 0 ≤ 2 * ρ by positivity)
    have hrel : 2 * ρ * (C * v ^ (-α)) = C * ρ ^ α * v ^ (-α) / 4 := by
      calc
        _ = 2 * (ρ ^ α * (1 / 8)) * (C * v ^ (-α)) := by nth_rw 1 [he]
        _ = _ := by ring
    rw [hrel] at hUp'
    nlinarith
  · linarith

/-- **Stable Laplace limit of the first generation (Theorem 2).** Let `V₀ > 0`, `0 ≤ d₀ < a₀`,
`u₁ > 0` and `b > 0`, and let `g` be measurable with `0 ≤ g ≤ G` on `[0, b]`, continuous at `b`
from the left (`ContinuousWithinAt g (Iic b) b`) and with `g(b) > 0`. Write `λ₀ = a₀ - d₀`,
`α = λ₀ / (λ₀ + b)`, `S(t) = firstScale a₀ d₀ b t = t^{1 + b/λ₀} e^{-(λ₀ + b) t}` and
`c_1 = firstConst (g b) a₀ λ₀ b`, and let `μ_t = firstGenerationLaw V₀ a₀ d₀ u₁ b g t` be the
law of `Z₁(t)`. Then:

* for every `θ ≥ 0`, `∫ e^{-θ S(t) n} dμ_t(n) → exp(-V₀ u₁ θ^α c_1)` as `t → ∞`;
* there is a probability law `V₁` on `[0, ∞)` with `∫ e^{-θ v} dV₁(v) = exp(-V₀ u₁ θ^α c_1)`
  for every `θ ≥ 0`, such that `∫ φ(S(t) n) dμ_t(n) → ∫ φ dV₁` for every bounded continuous
  `φ : ℝ → ℝ` (convergence in distribution of `S(t) Z₁(t)` to `V₁`);
* `V₁` is stable of index `α` (`IsStable`), and there are `C₁, C₂ > 0` with
  `C₁ v^{-α} ≤ P(V₁ > v) ≤ C₂ v^{-α}` for all large `v`.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 1.1, Theorem 2 and Eq. (1.1), with the constant of Eq. (3.8) and the
tail remark after Theorem 2; proof in Section 3. -/
public theorem firstGeneration_laplace_limit {V₀ a₀ d₀ u₁ b G : ℝ} {g : ℝ → ℝ}
    (hV₀ : 0 < V₀) (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hu₁ : 0 < u₁) (hb : 0 < b)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G)
    (hgc : ContinuousWithinAt g (Iic b) b) (hgb : 0 < g b) :
    (∀ θ : ℝ, 0 ≤ θ → Tendsto (fun t : ℝ => ∫ n : ℕ, exp (-(θ * firstScale a₀ d₀ b t * n))
        ∂(firstGenerationLaw V₀ a₀ d₀ u₁ b g t)) atTop
      (𝓝 (exp (-(V₀ * u₁ * θ ^ ((a₀ - d₀) / (a₀ - d₀ + b)) *
        firstConst (g b) a₀ (a₀ - d₀) b))))) ∧
    ∃ V : Measure ℝ, IsProbabilityMeasure V ∧ V (Iio 0) = 0 ∧
      (∀ θ : ℝ, 0 ≤ θ → ∫ v, exp (-(θ * v)) ∂V =
        exp (-(V₀ * u₁ * θ ^ ((a₀ - d₀) / (a₀ - d₀ + b)) * firstConst (g b) a₀ (a₀ - d₀) b))) ∧
      (∀ φ : ℝ →ᵇ ℝ, Tendsto (fun t : ℝ => ∫ n : ℕ, φ (firstScale a₀ d₀ b t * n)
        ∂(firstGenerationLaw V₀ a₀ d₀ u₁ b g t)) atTop (𝓝 (∫ v, φ v ∂V))) ∧
      IsStable V ((a₀ - d₀) / (a₀ - d₀ + b)) ∧
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ v in atTop,
        C₁ * v ^ (-((a₀ - d₀) / (a₀ - d₀ + b))) ≤ V.real (Ioi v) ∧
          V.real (Ioi v) ≤ C₂ * v ^ (-((a₀ - d₀) / (a₀ - d₀ + b)))
    := by
  set l := a₀ - d₀
  set L := l + b
  set α := l / L
  set c := firstConst (g b) a₀ l b
  let C := V₀ * u₁ * c
  have hl : 0 < l := sub_pos.mpr hda
  have hL : 0 < L := add_pos hl hb
  have hα : 0 < α := div_pos hl hL
  have hα₁ : α < 1 := (div_lt_one hL).mpr (lt_add_of_pos_right l hb)
  have ha : 0 < a₀ := hd₀.trans_lt hda
  have hc : 0 < c := by
    unfold c firstConst
    exact mul_pos (mul_pos (mul_pos (div_pos hgb hl) (rpow_pos_of_pos (by positivity) _))
      (Gamma_pos_of_pos hα)) (Gamma_pos_of_pos (sub_pos.mpr hα₁))
  have hC : 0 < C := mul_pos (mul_pos hV₀ hu₁) hc
  have hprob (t : ℝ) (ht : 0 ≤ t) :
      IsProbabilityMeasure (firstGenerationLaw V₀ a₀ d₀ u₁ b g t) := by
    let _ := finite_firstClusterIntensity hV₀.le hd₀ hda hu₁.le hb.le ht hgm hg
    exact probability_compoundPoissonLaw _
  have hraw (θ : ℝ) (hθ : 0 ≤ θ) :
      Tendsto (fun t : ℝ => ∫ n : ℕ, exp (-(θ * firstScale a₀ d₀ b t * n))
        ∂(firstGenerationLaw V₀ a₀ d₀ u₁ b g t)) atTop (𝓝 (exp (-(C * θ ^ α)))) := by
    rcases hθ.eq_or_lt with hθ₀ | hθ'
    · subst θ
      simp only [zero_mul, neg_zero, exp_zero, Real.zero_rpow hα.ne']
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      let _ := hprob t ht
      simp
    · have h := (((tendsto_clone_integral hd₀ hda hb hθ' hgm hg hgc).const_mul
        (u₁ * V₀)).neg).rexp
      have he : -(u₁ * V₀ * (θ ^ α * c)) = -(C * θ ^ α) := by dsimp [C]; ring
      change Tendsto _ atTop (𝓝 (exp (-(u₁ * V₀ * (θ ^ α * c))))) at h
      rw [he] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact (integral_firstGenerationLaw_exp hV₀.le hd₀ hda hu₁.le hb.le ht.le hgm hg
        (mul_nonneg hθ (mul_nonneg (Real.rpow_nonneg ht.le _) (exp_pos _).le))).symm
  have hCeq (θ : ℝ) : C * θ ^ α = V₀ * u₁ * θ ^ α * c := by dsimp [C]; ring
  refine ⟨fun θ hθ => by rw [← hCeq]; exact hraw θ hθ, ?_⟩
  let τ (t : ℝ) := max 0 t
  let ν (t : ℝ) : ProbabilityMeasure ℕ :=
    ⟨firstGenerationLaw V₀ a₀ d₀ u₁ b g (τ t), hprob _ (le_max_left _ _)⟩
  let f (t : ℝ) (n : ℕ) : ℝ := firstScale a₀ d₀ b (τ t) * n
  let μ (t : ℝ) := (ν t).map (f t)
  have hf (t : ℝ) : Measurable (f t) := Measurable.of_discrete
  have hsupp (t : ℝ) : ∀ᵐ x ∂(μ t : Measure ℝ), 0 ≤ x := by
    change ∀ᵐ x ∂(ν t).toMeasure.map (f t), x ∈ Ici 0
    refine (ae_map_iff (hf t).aemeasurable (p := fun x : ℝ => x ∈ Ici 0) measurableSet_Ici).mpr ?_
    exact Eventually.of_forall fun n => mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (le_max_left _ _) _) (exp_pos _).le) (Nat.cast_nonneg n)
  have hmap (F : ℝ → ℝ) (hF : Measurable F) :
      (fun t : ℝ => ∫ x, F x ∂(μ t : Measure ℝ)) =ᶠ[atTop]
        (fun t : ℝ => ∫ n : ℕ, F (firstScale a₀ d₀ b t * n)
          ∂(firstGenerationLaw V₀ a₀ d₀ u₁ b g t)) := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    change (∫ x, F x ∂(ν t).toMeasure.map (f t)) = _
    rw [integral_map (hf t).aemeasurable hF.aestronglyMeasurable]
    simp only [f, ν, τ, max_eq_right ht, ProbabilityMeasure.coe_mk]
  have hμL (θ : ℝ) (hθ : 0 ≤ θ) : Tendsto
      (fun t => ∫ x, exp (-(θ * x)) ∂(μ t : Measure ℝ)) atTop (𝓝 (exp (-(C * θ ^ α)))) := by
    have h := hmap (fun x => exp (-(θ * x))) (by fun_prop)
    exact (hraw θ hθ).congr' (by simpa only [mul_assoc] using h.symm)
  obtain ⟨P, hP, hL', hlim⟩ := exists_limit_of_laplace hα hsupp hμL
  have hP₀ : (P : Measure ℝ) (Iio 0) = 0 := by
    change (P : Measure ℝ) {x | x < 0} = 0
    simpa only [ae_iff, not_le] using hP
  refine ⟨P, inferInstance, hP₀, fun θ hθ => by rw [← hCeq]; exact hL' θ hθ, ?_,
    stable_of_laplace P hα (hα₁.le.trans (by norm_num)) hP hL',
    tail_of_laplace P hC hα hα₁ hP hL'⟩
  intro φ
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim φ).congr'
    (hmap φ φ.continuous.measurable)

end WantedExt.Biology.CancerGenomics.RandomFitnessGenerationsWanted
