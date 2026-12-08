/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bayesian.BetaBinomial
public import Domains.Biology.Epidemiology.VaccineEfficacy
public import Mathlib.Probability.CDF
import MathlibExt.Probability.Distributions.Multinomial

/-!
# Beta-binomial posterior for vaccine efficacy

For a surveillance-time ratio `r > 0` and a vaccine efficacy `v < 1`,
`binomialProbability r v` is the vaccine-arm case probability given the total number of cases.
On `(0, 1)`, its inverse is `efficacyOfBinomialProbability r`. The main theorem
`vaccine_efficacy_beta_binomial_posterior` shows independent Poisson counts with
positive incidence rates `rv`, `rp` and positive surveillance times `Tv`, `Tp`,
conditioned on their total, are binomial with that success probability, the parameter
map is for `r = Tv / Tp > 0` a strictly decreasing bijection from `(-∞, 1)` to
`(0, 1)`, and a `Beta(a, b)` prior with `a, b > 0` has, after `x ≤ n` vaccine-arm
cases, posterior `Beta(a + x, b + n - x)` whose efficacy image gives tail
probabilities and quantiles through the decreasing map.

Source: F. P. Polack, S. J. Thomas, N. Kitchin et al., "Safety and Efficacy of the BNT162b2
mRNA Covid-19 Vaccine", New England Journal of Medicine 383 (2020), 2603–2615,
https://doi.org/10.1056/NEJMoa2034577, "Statistical Analysis" and Table 2 footnotes.
-/

@[expose] public section

namespace WantedExt.Biology.VaccineEfficacyBetaBinomialWanted

open MeasureTheory ProbabilityTheory Set
open Cslib.MachineLearning.Bayesian
open Domains.Biology.Epidemiology.VaccineEfficacy

/-- For a surveillance-time ratio `r > 0` and a vaccine efficacy `v < 1`, the probability
`r (1 - v) / (1 + r (1 - v))` that a case falls in the vaccine arm, given the total number of
cases. The same formula is used for all real `r`, `v`, with `x / 0 = 0`. -/
noncomputable def binomialProbability (r v : ℝ) : ℝ :=
  r * (1 - v) / (1 + r * (1 - v))

/-- For `r > 0` and `θ ∈ (0, 1)`, the vaccine efficacy `1 - θ / (r (1 - θ))`, the efficacy
whose vaccine-arm case probability `binomialProbability r` is `θ`. The same formula is used for
all real `r`, `θ`, with `x / 0 = 0`. -/
noncomputable def efficacyOfBinomialProbability (r θ : ℝ) : ℝ :=
  1 - θ / (r * (1 - θ))

private theorem binomialProbability_mem_Ioo {r : ℝ} (hr : 0 < r) {v : ℝ} (hv : v < 1) :
    binomialProbability r v ∈ Ioo 0 1 := by
  unfold binomialProbability
  have hs : 0 < (1 : ℝ) - v := sub_pos.mpr hv
  have hrs : 0 < r * (1 - v) := mul_pos hr hs
  have hden : 0 < (1 : ℝ) + r * (1 - v) := by linarith
  exact ⟨div_pos hrs hden, by rw [div_lt_one hden]; linarith⟩
private theorem efficacy_lt_one {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    efficacyOfBinomialProbability r t < 1 := by
  simp only [mem_Ioo] at ht
  unfold efficacyOfBinomialProbability
  have ht1 : 0 < (1 : ℝ) - t := sub_pos.mpr ht.2
  have hden : 0 < r * (1 - t) := mul_pos hr ht1
  have hpos : 0 < t / (r * (1 - t)) := div_pos ht.1 hden
  linarith
private theorem efficacy_left_inv {r : ℝ} (hr : 0 < r) {v : ℝ} (hv : v < 1) :
    efficacyOfBinomialProbability r (binomialProbability r v) = v := by
  unfold binomialProbability efficacyOfBinomialProbability
  have hs : 0 < (1 : ℝ) - v := sub_pos.mpr hv
  have hden : (1 : ℝ) + r * (1 - v) ≠ 0 := ne_of_gt (by positivity)
  have h1f : (1 : ℝ) - r * (1 - v) / (1 + r * (1 - v)) = 1 / (1 + r * (1 - v)) := by
    field_simp
    ring
  rw [h1f]
  have hden2 : r * (1 / (1 + r * (1 - v))) ≠ 0 := by positivity
  field_simp
  ring
private theorem efficacy_right_inv {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    binomialProbability r (efficacyOfBinomialProbability r t) = t := by
  simp only [mem_Ioo] at ht
  unfold binomialProbability efficacyOfBinomialProbability
  have ht1 : 0 < (1 : ℝ) - t := sub_pos.mpr ht.2
  have hden : 0 < r * (1 - t) := mul_pos hr ht1
  have hden_ne : r * (1 - t) ≠ 0 := ne_of_gt hden
  have hsimp : (1 : ℝ) - (1 - t / (r * (1 - t))) = t / (r * (1 - t)) := by ring
  rw [hsimp]
  field_simp
  ring
private theorem strictAnti_binomialProbability {r : ℝ} (hr : 0 < r) :
    StrictAntiOn (binomialProbability r) (Iio 1) := by
  intro a ha b hb hab
  simp only [mem_Iio] at ha hb
  unfold binomialProbability
  have h1 : 0 < (1 : ℝ) + r * (1 - b) := by positivity
  have h2 : 0 < (1 : ℝ) + r * (1 - a) := by positivity
  rw [div_lt_div_iff₀ h1 h2]
  have hsb : (1 : ℝ) - b < 1 - a := by linarith
  have hmain : r * (1 - b) < r * (1 - a) := mul_lt_mul_of_pos_left hsb hr
  linear_combination hmain
private theorem strictAnti_efficacy {r : ℝ} (hr : 0 < r) :
    StrictAntiOn (efficacyOfBinomialProbability r) (Ioo 0 1) := by
  intro a ha b hb hab
  simp only [mem_Ioo] at ha hb
  unfold efficacyOfBinomialProbability
  have ha1 : 0 < (1 : ℝ) - a := sub_pos.mpr ha.2
  have hb1 : 0 < (1 : ℝ) - b := sub_pos.mpr hb.2
  have h1 : 0 < r * (1 - a) := mul_pos hr ha1
  have h2 : 0 < r * (1 - b) := mul_pos hr hb1
  have hdiv : a / (r * (1 - a)) < b / (r * (1 - b)) := by
    rw [div_lt_div_iff₀ h1 h2]
    have hmain : a * r < b * r := mul_lt_mul_of_pos_right hab hr
    linear_combination hmain
  linarith [hdiv]
private theorem bijOn_binomialProbability {r : ℝ} (hr : 0 < r) :
    BijOn (binomialProbability r) (Iio 1) (Ioo 0 1) := by
  refine ⟨?_, (strictAnti_binomialProbability hr).injOn, ?_⟩
  · intro v hv
    simp only [mem_Iio] at hv
    exact binomialProbability_mem_Ioo hr hv
  · intro t ht
    exact ⟨efficacyOfBinomialProbability r t, efficacy_lt_one hr ht, efficacy_right_inv hr ht⟩
private theorem measurable_efficacy {r : ℝ} : Measurable (efficacyOfBinomialProbability r) := by
  unfold efficacyOfBinomialProbability
  fun_prop
private theorem beta_singleton_zero {A B q : ℝ} : betaMeasure A B {q} = 0 := by
  rw [betaMeasure, withDensity_apply _ (measurableSet_singleton q), lintegral_singleton,
    Real.volume_singleton, mul_zero]
private theorem beta_diff_Ioo_zero {A B : ℝ} (s : Set ℝ) (hs : MeasurableSet s) :
    betaMeasure A B (s \ Ioo 0 1) = 0 := by
  rw [betaMeasure, withDensity_apply _ (hs.diff measurableSet_Ioo)]
  refine setLIntegral_eq_zero (hs.diff measurableSet_Ioo) fun x hx => ?_
  simp only [mem_sdiff, mem_Ioo] at hx
  rcases lt_or_ge 0 x with h0 | h0
  · by_cases h1 : x < 1
    · exact absurd ⟨h0, h1⟩ hx.2
    · exact betaPDF_eq_zero_of_one_le (le_of_not_gt h1)
  · exact betaPDF_eq_zero_of_nonpos h0
private theorem beta_eq_inter_Ioo {A B : ℝ} (s : Set ℝ) (hs : MeasurableSet s) :
    betaMeasure A B s = betaMeasure A B (s ∩ Ioo 0 1) := by
  have h : betaMeasure A B (s ∩ Ioo 0 1) + betaMeasure A B (s \ Ioo 0 1) =
      betaMeasure A B s := measure_inter_add_sdiff s measurableSet_Ioo
  rw [beta_diff_Ioo_zero s hs, add_zero] at h
  exact h.symm
private theorem cdf_beta_zero {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    cdf (betaMeasure A B) 0 = 0 := by
  have hprob := isProbabilityMeasureBeta ha hb
  rw [cdf_eq_real]
  have h0 : betaMeasure A B (Iic 0) = 0 := by
    rw [beta_eq_inter_Ioo _ measurableSet_Iic]
    have hempty : (Iic 0 : Set ℝ) ∩ Ioo 0 1 = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]
      rintro ⟨hle, hlt, -⟩
      exact absurd hlt (not_lt_of_ge hle)
    rw [hempty, measure_empty]
  rw [measureReal_def, h0, ENNReal.toReal_zero]
private theorem cdf_beta_one {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    cdf (betaMeasure A B) 1 = 1 := by
  have hprob := isProbabilityMeasureBeta ha hb
  rw [cdf_eq_real]
  have h1 : betaMeasure A B (Iic 1) = 1 := by
    rw [beta_eq_inter_Ioo _ measurableSet_Iic]
    have hsub : (Iic 1 : Set ℝ) ∩ Ioo 0 1 = Ioo 0 1 := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Ioo]
      constructor
      · rintro ⟨-, h0, h1⟩
        exact ⟨h0, h1⟩
      · rintro ⟨h0, h1⟩
        exact ⟨le_of_lt h1, h0, h1⟩
    rw [hsub]
    have huniv : betaMeasure A B univ = 1 := measure_univ
    have hinter : betaMeasure A B (univ ∩ Ioo 0 1) + betaMeasure A B (univ \ Ioo 0 1) =
        betaMeasure A B univ := measure_inter_add_sdiff univ measurableSet_Ioo
    rw [beta_diff_Ioo_zero univ MeasurableSet.univ, add_zero, huniv] at hinter
    simpa using hinter
  rw [measureReal_def, h1, ENNReal.toReal_one]
private theorem beta_Ioc_pos {A B q1 q2 : ℝ} (ha : 0 < A) (hb : 0 < B)
    (h1 : q1 ∈ Ioo 0 1) (h2 : q2 ∈ Ioo 0 1) (hlt : q1 < q2) :
    0 < betaMeasure A B (Ioc q1 q2) := by
  simp only [mem_Ioo] at h1 h2
  rw [betaMeasure, withDensity_apply _ measurableSet_Ioc]
  have hmeas : Measurable (betaPDF A B) :=
    ENNReal.measurable_ofReal.comp (measurable_betaPDFReal A B)
  rw [setLIntegral_pos_iff hmeas]
  have hsub : Ioc q1 q2 ⊆ Function.support (betaPDF A B) := by
    intro x hx
    simp only [mem_Ioc] at hx
    have hx0 : 0 < x := lt_of_le_of_lt h1.1.le hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 h2.2
    rw [Function.mem_support]
    have hpos : 0 < betaPDFReal A B x := betaPDFReal_pos hx0 hx1 ha hb
    have hpos2 : 0 < ENNReal.ofReal (betaPDFReal A B x) :=
      ENNReal.ofReal_pos.mpr hpos
    exact hpos2.ne'
  rw [Set.inter_eq_self_of_subset_right hsub, Real.volume_Ioc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
private theorem strictMono_cdf_beta {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    StrictMonoOn (cdf (betaMeasure A B)) (Ioo 0 1) := by
  have hprob := isProbabilityMeasureBeta ha hb
  intro q1 h1 q2 h2 hlt
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def]
  have hIoc_pos : 0 < betaMeasure A B (Ioc q1 q2) := beta_Ioc_pos ha hb h1 h2 hlt
  have hdisj : Disjoint (Iic q1 : Set ℝ) (Ioc q1 q2) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => (not_lt_of_ge hx1) hx2.1
  have hunion : (Iic q1 : Set ℝ) ∪ Ioc q1 q2 = Iic q2 := by
    ext x
    simp only [mem_union, mem_Iic, mem_Ioc]
    constructor
    · rintro (hle | ⟨hlt1, hle2⟩)
      · exact le_trans hle hlt.le
      · exact hle2
    · intro hle
      rcases lt_or_ge q1 x with h | h
      · exact Or.inr ⟨h, hle⟩
      · exact Or.inl h
  have hmu : betaMeasure A B (Iic q1 ∪ Ioc q1 q2) =
      betaMeasure A B (Iic q1) + betaMeasure A B (Ioc q1 q2) :=
    measure_union hdisj measurableSet_Ioc
  rw [hunion] at hmu
  have hlt_enn : betaMeasure A B (Iic q1) < betaMeasure A B (Iic q2) := by
    have hlt2 : betaMeasure A B (Iic q1) <
        betaMeasure A B (Iic q1) + betaMeasure A B (Ioc q1 q2) :=
      ENNReal.lt_add_right (measure_ne_top _ _) hIoc_pos.ne'
    rwa [← hmu] at hlt2
  exact ENNReal.toReal_strict_mono (measure_ne_top _ _) hlt_enn
private theorem continuous_cdf_beta {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    Continuous (cdf (betaMeasure A B)) := by
  have hprob := isProbabilityMeasureBeta ha hb
  rw [continuous_iff_continuousAt]
  intro a
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · have hleftLim : Function.leftLim (cdf (betaMeasure A B)) a =
        cdf (betaMeasure A B) a := by
      have hsing : (cdf (betaMeasure A B)).measure {a} =
          ENNReal.ofReal (cdf (betaMeasure A B) a -
            Function.leftLim (cdf (betaMeasure A B)) a) :=
        StieltjesFunction.measure_singleton _ _
      rw [measure_cdf, beta_singleton_zero] at hsing
      have hle : Function.leftLim (cdf (betaMeasure A B)) a ≤
          cdf (betaMeasure A B) a :=
        (monotone_cdf _).leftLim_le le_rfl
      have h0 : cdf (betaMeasure A B) a -
          Function.leftLim (cdf (betaMeasure A B)) a ≤ 0 :=
        ENNReal.ofReal_eq_zero.mp hsing.symm
      have heq : cdf (betaMeasure A B) a -
          Function.leftLim (cdf (betaMeasure A B)) a = 0 := by
        have hnonneg : 0 ≤ cdf (betaMeasure A B) a -
            Function.leftLim (cdf (betaMeasure A B)) a := by linarith
        exact le_antisymm h0 hnonneg
      linarith
    have hIio : ContinuousWithinAt (cdf (betaMeasure A B)) (Iio a) a := by
      rw [(monotone_cdf _).continuousWithinAt_Iio_iff_leftLim_eq]
      exact hleftLim
    have hIic_eq : (Iic a : Set ℝ) = insert a (Iio a) := by
      ext x
      simp only [mem_Iic, mem_insert_iff, mem_Iio]
      exact ⟨fun hle => le_iff_eq_or_lt.mp hle, fun h => le_iff_eq_or_lt.mpr h⟩
    rw [hIic_eq]
    exact hIio.insert
  · exact (cdf (betaMeasure A B)).right_continuous' a

/-- **Beta-binomial posterior for vaccine efficacy.** Independent Poisson case counts with
positive incidence rates `rv`, `rp` and positive surveillance times `Tv`, `Tp`, conditioned on
the total `n`, give a binomial vaccine-arm count with success probability
`θ = r * (1 - VE) / (1 + r * (1 - VE))`, where `r = Tv / Tp` and
`VE = vaccineEfficacy rv rp`. The nuisance incidence rate cancels.

For `r > 0`, this parameter map is a strictly decreasing bijection from `(-∞, 1)` to
`(0, 1)`, with decreasing inverse `g θ = 1 - θ / (r * (1 - θ))`.
A `Beta(a, b)` prior with `a, b > 0`, after `x ≤ n` vaccine-arm cases, has posterior
`Beta(a + x, b + (n - x))`. Its efficacy posterior is the image measure under `g`.
For every `v₀ < 1`, its probability of efficacy strictly above `v₀` equals the posterior
probability of `θ` strictly below `binomialProbability r v₀`. Interior quantiles reverse
order: the unique `θ` with posterior CDF value `1 - p` maps to an efficacy with CDF value `p`,
for `0 < p < 1`. Quantiles are expressed using CDF equalities for these continuous laws.

Measurability of the counts and a probability measure on their sample space are explicit
conditions of the Poisson model; `x ≤ n` ensures the observation has positive evidence.
The conditional law and posterior use the models of `hasLaw_cond_binomial` and
`posterior_binomialKernel_betaMeasure`.

Source: F. P. Polack, S. J. Thomas, N. Kitchin et al., "Safety and Efficacy of the BNT162b2
mRNA Covid-19 Vaccine", New England Journal of Medicine 383 (2020), 2603–2615,
https://doi.org/10.1056/NEJMoa2034577, "Statistical Analysis" and Table 2 footnotes. -/
public theorem vaccine_efficacy_beta_binomial_posterior
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Xv Xp : Ω → ℕ) (rv rp Tv Tp a b : ℝ)
    (hrv : 0 < rv) (hrp : 0 < rp) (hTv : 0 < Tv) (hTp : 0 < Tp)
    (hXv : Measurable Xv) (hXp : Measurable Xp)
    (hPv : HasLaw Xv (poissonMeasure (Real.toNNReal (rv * Tv))) P)
    (hPp : HasLaw Xp (poissonMeasure (Real.toNNReal (rp * Tp))) P)
    (hindep : IndepFun Xv Xp P) (ha : 0 < a) (hb : 0 < b)
    (n x : ℕ) (hx : x ≤ n) :
    haveI := isProbabilityMeasureBeta ha hb
    let r := Tv / Tp
    let VE := vaccineEfficacy rv rp
    let θ := binomialProbability r VE
    let πθ := ((binomialKernel n)†(betaMeasure a b)) x
    let πVE := Measure.map (efficacyOfBinomialProbability r) πθ
    0 < r ∧ VE < 1 ∧ θ ∈ Ioo 0 1 ∧
    θ = (rv * Tv) / (rv * Tv + rp * Tp) ∧
    HasLaw Xv (binomialKernel n θ) (cond P {ω | Xv ω + Xp ω = n}) ∧
    StrictAntiOn (binomialProbability r) (Iio 1) ∧
    BijOn (binomialProbability r) (Iio 1) (Ioo 0 1) ∧
    StrictAntiOn (efficacyOfBinomialProbability r) (Ioo 0 1) ∧
    (∀ v : ℝ, v < 1 →
      efficacyOfBinomialProbability r (binomialProbability r v) = v) ∧
    (∀ t : ℝ, t ∈ Ioo 0 1 →
      efficacyOfBinomialProbability r t < 1 ∧
      binomialProbability r (efficacyOfBinomialProbability r t) = t) ∧
    πθ = betaMeasure (a + x) (b + (n - x : ℕ)) ∧
    πVE = Measure.map (efficacyOfBinomialProbability r)
      (betaMeasure (a + x) (b + (n - x : ℕ))) ∧
    (∀ v₀ : ℝ, v₀ < 1 → πVE (Ioi v₀) = πθ (Iio (binomialProbability r v₀))) ∧
    (∀ p : ℝ, p ∈ Ioo 0 1 → ∃! q : ℝ, q ∈ Ioo 0 1 ∧ cdf πθ q = 1 - p) ∧
    (∀ p q : ℝ, p ∈ Ioo 0 1 → q ∈ Ioo 0 1 →
      (cdf πθ q = 1 - p ↔ cdf πVE (efficacyOfBinomialProbability r q) = p))
    := by
  have hBetaI := isProbabilityMeasureBeta ha hb
  have hr : 0 < Tv / Tp := div_pos hTv hTp
  have hVE : vaccineEfficacy rv rp < 1 := (vaccineEfficacy_lt_one_iff hrp).mpr hrv
  have hθmem : binomialProbability (Tv / Tp) (vaccineEfficacy rv rp) ∈ Ioo 0 1 :=
    binomialProbability_mem_Ioo hr hVE
  have hθeq : binomialProbability (Tv / Tp) (vaccineEfficacy rv rp) =
      (rv * Tv) / (rv * Tv + rp * Tp) := by
    unfold binomialProbability vaccineEfficacy
    have hrpne : rp ≠ 0 := ne_of_gt hrp
    have hTpne : Tp ≠ 0 := ne_of_gt hTp
    have hsum : rv * Tv + rp * Tp ≠ 0 := ne_of_gt (by positivity)
    have hsum2 : rp * Tp + rv * Tv ≠ 0 := ne_of_gt (by positivity)
    have hrpTp : rp * Tp ≠ 0 := ne_of_gt (mul_pos hrp hTp)
    have hden : (1 : ℝ) + Tv / Tp * (1 - (1 - rv / rp)) ≠ 0 := by
      have h1 : 0 < (1 : ℝ) - (1 - rv / rp) := by
        have hdiv : 0 < rv / rp := div_pos hrv hrp
        linarith
      have h2 : 0 < Tv / Tp * (1 - (1 - rv / rp)) := mul_pos (div_pos hTv hTp) h1
      linarith
    have hS : rp * Tp + rv * Tv ≠ 0 := hsum2
    have hsub : rp - (rp - rv) = rv := by ring
    field_simp
    rw [hsub]
    have hS2 : Tv * rv + Tp * rp ≠ 0 := ne_of_gt (by positivity)
    rw [show Tp * rp + Tv * rv = Tv * rv + Tp * rp by ring]
    exact mul_div_cancel_right₀ rv hS2
  have hHasLaw : HasLaw Xv
      (binomialKernel n (binomialProbability (Tv / Tp) (vaccineEfficacy rv rp)))
      (cond P {ω | Xv ω + Xp ω = n}) := by
    have hμv : 0 < rv * Tv := mul_pos hrv hTv
    have hμp : 0 < rp * Tp := mul_pos hrp hTp
    have ha_pos : 0 < Real.toNNReal (rv * Tv) := (Real.toNNReal_pos).mpr hμv
    have hb_pos : 0 < Real.toNNReal (rp * Tp) := (Real.toNNReal_pos).mpr hμp
    have hab : 0 < Real.toNNReal (rv * Tv) + Real.toNNReal (rp * Tp) :=
      add_pos ha_pos hb_pos
    have hcond := hasLaw_cond_binomial hab hXv hXp hPv hPp hindep n
    have hθIcc : binomialProbability (Tv / Tp) (vaccineEfficacy rv rp) ∈ Icc 0 1 :=
      Ioo_subset_Icc_self hθmem
    have hcoe : ((Real.toNNReal (rv * Tv) : NNReal) : ℝ) /
          (((Real.toNNReal (rv * Tv) + Real.toNNReal (rp * Tp) : NNReal)) : ℝ) =
        binomialProbability (Tv / Tp) (vaccineEfficacy rv rp) := by
      rw [NNReal.coe_add, Real.coe_toNNReal _ hμv.le, Real.coe_toNNReal _ hμp.le, hθeq]
    have hbin_eq : binomial n
          ⟨((Real.toNNReal (rv * Tv) : NNReal) : ℝ) /
            (((Real.toNNReal (rv * Tv) + Real.toNNReal (rp * Tp) : NNReal)) : ℝ),
          div_nonneg (NNReal.coe_nonneg _) (add_nonneg (NNReal.coe_nonneg _)
            (NNReal.coe_nonneg _)),
          div_le_one_of_le₀ (le_add_of_nonneg_right (NNReal.coe_nonneg _))
            (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))⟩ =
        binomialKernel n (binomialProbability (Tv / Tp) (vaccineEfficacy rv rp)) := by
      change binomial n _ = binomial n _
      congr 1
      have hproj := projIcc_of_mem zero_le_one hθIcc
      rw [hproj]
      exact Subtype.ext hcoe
    exact ⟨hcond.aemeasurable, hcond.map_eq.trans hbin_eq⟩
  have hStrict1 : StrictAntiOn (binomialProbability (Tv / Tp)) (Iio 1) :=
    strictAnti_binomialProbability hr
  have hBij : BijOn (binomialProbability (Tv / Tp)) (Iio 1) (Ioo 0 1) :=
    bijOn_binomialProbability hr
  have hStrict2 : StrictAntiOn (efficacyOfBinomialProbability (Tv / Tp)) (Ioo 0 1) :=
    strictAnti_efficacy hr
  have hLeft : ∀ v : ℝ, v < 1 →
      efficacyOfBinomialProbability (Tv / Tp) (binomialProbability (Tv / Tp) v) = v :=
    fun v hv => efficacy_left_inv hr hv
  have hRight : ∀ t : ℝ, t ∈ Ioo 0 1 →
      efficacyOfBinomialProbability (Tv / Tp) t < 1 ∧
      binomialProbability (Tv / Tp) (efficacyOfBinomialProbability (Tv / Tp) t) = t :=
    fun t ht => ⟨efficacy_lt_one hr ht, efficacy_right_inv hr ht⟩
  have hPost : ((binomialKernel n)†(betaMeasure a b)) x =
      betaMeasure (a + x) (b + (n - x : ℕ)) :=
    posterior_binomialKernel_betaMeasure ha hb hx
  have hMap : Measure.map (efficacyOfBinomialProbability (Tv / Tp))
      (((binomialKernel n)†(betaMeasure a b)) x) =
      Measure.map (efficacyOfBinomialProbability (Tv / Tp))
      (betaMeasure (a + x) (b + (n - x : ℕ))) := by
    rw [hPost]
  have hTail : ∀ v₀ : ℝ, v₀ < 1 →
      Measure.map (efficacyOfBinomialProbability (Tv / Tp))
        (((binomialKernel n)†(betaMeasure a b)) x) (Ioi v₀) =
        (((binomialKernel n)†(betaMeasure a b)) x)
        (Iio (binomialProbability (Tv / Tp) v₀)) := by
    intro v₀ hv₀
    rw [hMap, hPost, Measure.map_apply measurable_efficacy measurableSet_Ioi,
      beta_eq_inter_Ioo _ (measurable_efficacy measurableSet_Ioi),
      beta_eq_inter_Ioo _ measurableSet_Iio]
    have hfmem : binomialProbability (Tv / Tp) v₀ ∈ Ioo 0 1 :=
      binomialProbability_mem_Ioo hr hv₀
    have hginv : efficacyOfBinomialProbability (Tv / Tp)
        (binomialProbability (Tv / Tp) v₀) = v₀ := efficacy_left_inv hr hv₀
    have hiff_all : ∀ t : ℝ, t ∈ Ioo 0 1 →
        (efficacyOfBinomialProbability (Tv / Tp) t > v₀ ↔
          t < binomialProbability (Tv / Tp) v₀) := by
      intro t ht
      conv_lhs => rw [← hginv]
      exact (strictAnti_efficacy hr).lt_iff_gt hfmem ht
    have hset : (efficacyOfBinomialProbability (Tv / Tp) ⁻¹' Ioi v₀) ∩ Ioo 0 1 =
        Iio (binomialProbability (Tv / Tp) v₀) ∩ Ioo 0 1 := by
      ext t
      simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Iio, mem_Ioo]
      constructor
      · rintro ⟨hgt, ht0, ht1⟩
        exact ⟨(hiff_all t ⟨ht0, ht1⟩).mp hgt, ht0, ht1⟩
      · rintro ⟨hlt, ht0, ht1⟩
        exact ⟨(hiff_all t ⟨ht0, ht1⟩).mpr hlt, ht0, ht1⟩
    rw [hset]
  have hA : 0 < a + (x : ℝ) := by positivity
  have hB : 0 < b + ((n - x : ℕ) : ℝ) := by positivity
  have hProbAB := isProbabilityMeasureBeta hA hB
  have hCdfCorr : ∀ p q : ℝ, p ∈ Ioo 0 1 → q ∈ Ioo 0 1 →
      (cdf (((binomialKernel n)†(betaMeasure a b)) x) q = 1 - p ↔
        cdf (Measure.map (efficacyOfBinomialProbability (Tv / Tp))
          (((binomialKernel n)†(betaMeasure a b)) x))
          (efficacyOfBinomialProbability (Tv / Tp) q) = p) := by
    intro p q hp hq
    rw [hPost]
    have hMain : cdf (Measure.map (efficacyOfBinomialProbability (Tv / Tp))
          (betaMeasure (a + x) (b + (n - x : ℕ))))
          (efficacyOfBinomialProbability (Tv / Tp) q) =
        1 - cdf (betaMeasure (a + x) (b + (n - x : ℕ))) q := by
      rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
        Measure.map_apply measurable_efficacy measurableSet_Iic]
      have hsetIci : (efficacyOfBinomialProbability (Tv / Tp) ⁻¹'
            (Iic (efficacyOfBinomialProbability (Tv / Tp) q))) ∩ Ioo 0 1 =
          Ici q ∩ Ioo 0 1 := by
        ext t
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ici, mem_Ioo]
        constructor
        · rintro ⟨hle, ht0, ht1⟩
          have ht : t ∈ Ioo 0 1 := ⟨ht0, ht1⟩
          have hiff : efficacyOfBinomialProbability (Tv / Tp) t ≤
              efficacyOfBinomialProbability (Tv / Tp) q ↔ q ≤ t :=
            (strictAnti_efficacy hr).le_iff_ge ht hq
          exact ⟨hiff.mp hle, ht0, ht1⟩
        · rintro ⟨hle, ht0, ht1⟩
          have ht : t ∈ Ioo 0 1 := ⟨ht0, ht1⟩
          have hiff : efficacyOfBinomialProbability (Tv / Tp) t ≤
              efficacyOfBinomialProbability (Tv / Tp) q ↔ q ≤ t :=
            (strictAnti_efficacy hr).le_iff_ge ht hq
          exact ⟨hiff.mpr hle, ht0, ht1⟩
      have hpre_eq : betaMeasure (a + x) (b + (n - x : ℕ))
            (efficacyOfBinomialProbability (Tv / Tp) ⁻¹'
              (Iic (efficacyOfBinomialProbability (Tv / Tp) q))) =
          betaMeasure (a + x) (b + (n - x : ℕ)) (Ici q) := by
        rw [beta_eq_inter_Ioo _ (measurable_efficacy measurableSet_Iic),
          beta_eq_inter_Ioo _ measurableSet_Ici, hsetIci]
      rw [hpre_eq]
      have hdisj : Disjoint (Ici q : Set ℝ) (Iio q) :=
        Set.disjoint_left.mpr fun x h1 h2 => (not_lt_of_ge h1) h2
      have hunion : (Ici q : Set ℝ) ∪ Iio q = univ := Ici_union_Iio
      have hsum : betaMeasure (a + x) (b + (n - x : ℕ)) (Ici q) +
          betaMeasure (a + x) (b + (n - x : ℕ)) (Iio q) = 1 := by
        have hmu : betaMeasure (a + x) (b + (n - x : ℕ)) (Ici q ∪ Iio q) =
            betaMeasure (a + x) (b + (n - x : ℕ)) (Ici q) +
            betaMeasure (a + x) (b + (n - x : ℕ)) (Iio q) :=
          measure_union hdisj measurableSet_Iio
        rw [hunion, measure_univ] at hmu
        exact hmu.symm
      have hIic_eq : (Iic q : Set ℝ) = Iio q ∪ {q} := by
        ext x
        simp only [mem_Iic]
        exact ⟨fun hle => le_iff_lt_or_eq.mp hle, fun h => le_iff_lt_or_eq.mpr h⟩
      have hdisj2 : Disjoint (Iio q : Set ℝ) {q} :=
        Set.disjoint_left.mpr fun x h1 h2 => by
          rw [h2] at h1
          exact lt_irrefl q h1
      have hIio_eq_Iic : betaMeasure (a + x) (b + (n - x : ℕ)) (Iio q) =
          betaMeasure (a + x) (b + (n - x : ℕ)) (Iic q) := by
        have hmu2 : betaMeasure (a + x) (b + (n - x : ℕ)) (Iio q ∪ {q}) =
            betaMeasure (a + x) (b + (n - x : ℕ)) (Iio q) +
            betaMeasure (a + x) (b + (n - x : ℕ)) {q} :=
          measure_union hdisj2 (measurableSet_singleton q)
        rw [← hIic_eq] at hmu2
        rw [beta_singleton_zero, add_zero] at hmu2
        exact hmu2.symm
      have hfin1 : betaMeasure (a + x) (b + (n - x : ℕ)) (Ici q) ≠ ⊤ :=
        measure_ne_top _ _
      have hfin2 : betaMeasure (a + x) (b + (n - x : ℕ)) (Iio q) ≠ ⊤ :=
        measure_ne_top _ _
      have htoReal : (betaMeasure (a + x) (b + (n - x : ℕ)) (Ici q)).toReal +
          (betaMeasure (a + x) (b + (n - x : ℕ)) (Iio q)).toReal = 1 := by
        have hcongr := congrArg ENNReal.toReal hsum
        rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_one] at hcongr
        exact hcongr
      rw [hIio_eq_Iic] at htoReal
      linarith
    rw [hMain]
    constructor
    · intro h
      linarith
    · intro h
      linarith
  have hQuant : ∀ p : ℝ, p ∈ Ioo 0 1 → ∃! q : ℝ,
      q ∈ Ioo 0 1 ∧ cdf (((binomialKernel n)†(betaMeasure a b)) x) q = 1 - p := by
    intro p hp
    rw [hPost]
    have h0 : cdf (betaMeasure (a + x) (b + (n - x : ℕ))) 0 = 0 :=
      cdf_beta_zero hA hB
    have h1 : cdf (betaMeasure (a + x) (b + (n - x : ℕ))) 1 = 1 :=
      cdf_beta_one hA hB
    have hmem : (1 - p) ∈ Ioo (cdf (betaMeasure (a + x) (b + (n - x : ℕ))) 0)
        (cdf (betaMeasure (a + x) (b + (n - x : ℕ))) 1) := by
      rw [h0, h1]
      simp only [mem_Ioo] at hp ⊢
      constructor <;> linarith
    have hsub := intermediate_value_Ioo zero_le_one
      (continuous_cdf_beta hA hB).continuousOn
    have hex : (1 - p) ∈ (cdf (betaMeasure (a + x) (b + (n - x : ℕ)))) '' Ioo 0 1 :=
      hsub hmem
    obtain ⟨q0, hq0mem, hq0eq⟩ := hex
    refine ⟨q0, ⟨hq0mem, hq0eq⟩, fun y hy => ?_⟩
    obtain ⟨hymem, hyeq⟩ := hy
    rcases lt_trichotomy y q0 with h | h | h
    · have hlt := (strictMono_cdf_beta hA hB) hymem hq0mem h
      rw [hyeq, hq0eq] at hlt
      exact absurd hlt (lt_irrefl _)
    · exact h
    · have hlt := (strictMono_cdf_beta hA hB) hq0mem hymem h
      rw [hyeq, hq0eq] at hlt
      exact absurd hlt (lt_irrefl _)
  refine ⟨hr, hVE, hθmem, hθeq, hHasLaw, hStrict1, hBij, hStrict2, hLeft, hRight, hPost,
    hMap, hTail, hQuant, hCdfCorr⟩

end WantedExt.Biology.VaccineEfficacyBetaBinomialWanted
