/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.CDF

import MathlibExt.Probability.StochasticDominationCharacterizations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Transmission by symptom status

A fraction `p` of infections never become symptomatic and transmit with relative infectiousness
`r` compared with infections that become symptomatic. Symptomatic infections have an incubation
period with distribution function `F` and an infectiousness profile, a probability density `I` on
`[0, ∞)` of the time since infection at which they transmit, independent of the incubation period.
The shares of all transmission due to never-symptomatic infections, to symptomatic infections
after onset and to symptomatic infections before onset are

* `T_ns = p r / (p r + 1 - p)` (`neverSymptomaticShare`, which is `0` at `p = 1`, `r = 0`, where
  no infection transmits, by Lean's `0 / 0 = 0`),
* `T_s = (1 - T_ns) ∫₀^∞ F(τ) I(τ) dτ` (`symptomaticShare`),
* `T_ps = (1 - T_ns) ∫₀^∞ (1 - F(τ)) I(τ) dτ` (`presymptomaticShare`).

`transmission_decomposition` shows that they add up to `1`, each lying in `[0, 1]`; that `T_ns`
is monotone in `p` on `[0, 1]` and in `r` on `[0, ∞)`, with `T_ns = 9 / 37` at `p = 0.3`,
`r = 0.75`; that shifting the
infectiousness profile later in the sense of first-order stochastic dominance does not decrease
`T_s` and does not increase `T_ps`; and that isolation of symptomatic cases from their onset, with
no other measure, prevents at most the share `T_s` of transmission (`isolationPreventedShare`),
so that at least `T_ns + T_ps` remains.

Source: M. A. Johansson, T. M. Quandelacy, S. Kada, P. V. Prasad, M. Steele, J. T. Brooks et al.,
"SARS-CoV-2 transmission from people without COVID-19 symptoms", JAMA Network Open 4 (2021)
e2035057, Methods (the formula for `T_ns` and the daily proportion `(1 - T_ns) F(t) I(t)` of
transmission after onset; the source prints the one before onset as `1 - T_s(t) - T_ns`, read here
as `(1 - T_ns) (1 - F(t)) I(t)`), Results and the legend of Figure 1,
https://doi.org/10.1001/jamanetworkopen.2020.35057 (PMC7791354).
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.TransmissionBySymptomStatus

open MeasureTheory ProbabilityTheory Set

/-- **Share of transmission from never-symptomatic infections.** If a fraction `p` of infections
never become symptomatic and these transmit with relative infectiousness `r` compared with
infections that become symptomatic, never-symptomatic infections cause the share
`T_ns = p r / (p r + 1 - p)` of all transmission. When `p = 1` and `r = 0` no infection transmits
and the quotient is `0 / 0`, which Lean evaluates to `0`.

Source: M. A. Johansson, T. M. Quandelacy, S. Kada, P. V. Prasad, M. Steele, J. T. Brooks et al.,
"SARS-CoV-2 transmission from people without COVID-19 symptoms", JAMA Network Open 4 (2021)
e2035057, Methods. -/
noncomputable def neverSymptomaticShare (p r : ℝ) : ℝ :=
  p * r / (p * r + 1 - p)

/-- **Share of transmission from symptomatic infections after onset.** For infections that become
symptomatic, let `F` be the distribution function of the incubation period (time from infection to
symptom onset) and `I` a probability density on `[0, ∞)` of the time since infection at which they
transmit, independent of the incubation period. Symptomatic infections after their onset cause the
share `T_s = (1 - T_ns) ∫₀^∞ F(τ) I(τ) dτ` of all transmission, where `T_ns` is
`neverSymptomaticShare p r`.

Source: M. A. Johansson, T. M. Quandelacy, S. Kada, P. V. Prasad, M. Steele, J. T. Brooks et al.,
"SARS-CoV-2 transmission from people without COVID-19 symptoms", JAMA Network Open 4 (2021)
e2035057, Methods (daily proportions; their integral over time is derived here). -/
noncomputable def symptomaticShare (p r : ℝ) (F I : ℝ → ℝ) : ℝ :=
  (1 - neverSymptomaticShare p r) * ∫ τ in Ici 0, F τ * I τ

/-- **Share of transmission from symptomatic infections before onset.** With `F` and `I` as in
`symptomaticShare`, symptomatic infections before their onset cause the share
`T_ps = (1 - T_ns) ∫₀^∞ (1 - F(τ)) I(τ) dτ` of all transmission, where `T_ns` is
`neverSymptomaticShare p r`.

Source: M. A. Johansson, T. M. Quandelacy, S. Kada, P. V. Prasad, M. Steele, J. T. Brooks et al.,
"SARS-CoV-2 transmission from people without COVID-19 symptoms", JAMA Network Open 4 (2021)
e2035057, Methods (daily proportions; the source prints the one before onset as
`T_ps(t) = 1 - T_s(t) - T_ns`; derived here: its reading `(1 - T_ns) (1 - F(τ)) I(τ)` as the rate,
at time `τ` since infection, of transmission from symptomatic infections before onset, as a share of
all transmission, and the integral over time). -/
noncomputable def presymptomaticShare (p r : ℝ) (F I : ℝ → ℝ) : ℝ :=
  (1 - neverSymptomaticShare p r) * ∫ τ in Ici 0, (1 - F τ) * I τ

/-- **Share of transmission prevented by isolation at symptom onset.** Let `μ` be the law of the
incubation period of symptomatic infections and `I` their infectiousness profile, independent of
the incubation period, as in `symptomaticShare`. Isolation of symptomatic cases from their onset,
with no other measure, blocks the proportion `e τ u` of the transmission at time `τ` since
infection of a symptomatic case whose symptoms began at time `u ≤ τ`; it leaves never-symptomatic
infections and transmission before onset untouched. It prevents the share
`(1 - T_ns) ∫₀^∞ (∫_{u ≤ τ} e(τ, u) dμ(u)) I(τ) dτ` of all transmission, where `T_ns` is
`neverSymptomaticShare p r`. Immediate and complete isolation at onset is `e τ u = 1` for `u ≤ τ`.

Source: M. A. Johansson, T. M. Quandelacy, S. Kada, P. V. Prasad, M. Steele, J. T. Brooks et al.,
"SARS-CoV-2 transmission from people without COVID-19 symptoms", JAMA Network Open 4 (2021)
e2035057, legend of Figure 1 (the share of transmission from symptomatic individuals as the most
that immediate isolation of all symptomatic cases can control); derived here: this model of
isolation. -/
noncomputable def isolationPreventedShare (p r : ℝ) (μ : Measure ℝ) (I : ℝ → ℝ)
    (e : ℝ → ℝ → ℝ) : ℝ :=
  (1 - neverSymptomaticShare p r) * ∫ τ in Ici 0, (∫ u in Iic τ, e τ u ∂μ) * I τ

private theorem neverSymptomaticShare_mem_Icc {p r : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hr : 0 ≤ r) : neverSymptomaticShare p r ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hp0, hp1⟩ := hp
  have hnum : 0 ≤ p * r := mul_nonneg hp0 hr
  have hle : p * r ≤ p * r + 1 - p := by linarith
  exact ⟨div_nonneg hnum (hnum.trans hle), div_le_one_of_le₀ hle (hnum.trans hle)⟩

private theorem monotoneOn_neverSymptomaticShare_left {r : ℝ} (hr : 0 ≤ r) :
    MonotoneOn (fun p => neverSymptomaticShare p r) (Icc 0 1) := by
  intro p ⟨hp0, hp1⟩ q ⟨hq0, hq1⟩ hpq
  simp only [neverSymptomaticShare]
  rcases hr.eq_or_lt with rfl | hr0
  · simp
  · have hden : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 < x * r + 1 - x := fun x hx0 hx1 => by
      rcases hx1.lt_or_eq with hx1 | rfl
      · nlinarith [mul_nonneg hx0 hr0.le]
      · linarith
    rw [div_le_div_iff₀ (hden p hp0 hp1) (hden q hq0 hq1)]
    nlinarith [mul_le_mul_of_nonneg_right hpq hr0.le]

private theorem monotoneOn_neverSymptomaticShare_right {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    MonotoneOn (neverSymptomaticShare p) (Ici 0) := by
  intro r hr s hs hrs
  obtain ⟨hp0, hp1⟩ := hp
  rw [mem_Ici] at hr hs
  simp only [neverSymptomaticShare]
  have hds : 0 ≤ p * s + 1 - p := by nlinarith [mul_nonneg hp0 hs]
  rcases (show 0 ≤ p * r + 1 - p by nlinarith [mul_nonneg hp0 hr]).eq_or_lt with h | hdr
  · rw [← h, div_zero]
    exact div_nonneg (mul_nonneg hp0 hs) hds
  · have hds' : 0 < p * s + 1 - p := by nlinarith [mul_le_mul_of_nonneg_left hrs hp0]
    rw [div_le_div_iff₀ hdr hds']
    nlinarith [mul_le_mul_of_nonneg_left hrs (mul_nonneg hp0 (sub_nonneg.2 hp1))]

private theorem neverSymptomaticShare_baseline :
    neverSymptomaticShare (3 / 10) (3 / 4) = 9 / 37 := by
  norm_num [neverSymptomaticShare]

private theorem norm_cdf_le_one (μ : Measure ℝ) (τ : ℝ) : ‖cdf μ τ‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg μ τ)]
  exact cdf_le_one μ τ

private theorem integrableOn_cdf_mul (μ : Measure ℝ) {I : ℝ → ℝ} (hI : IntegrableOn I (Ici 0)) :
    IntegrableOn (fun τ => cdf μ τ * I τ) (Ici 0) :=
  Integrable.bdd_mul (c := 1) hI (monotone_cdf μ).measurable.aestronglyMeasurable
    (ae_of_all _ (norm_cdf_le_one μ))

/-- The integral of `F · I` lies in `[0, 1]`, and that of `(1 - F) · I` is its complement. -/
private theorem integral_cdf_mul (μ : Measure ℝ) {I : ℝ → ℝ} (hI0 : ∀ τ ∈ Ici (0 : ℝ), 0 ≤ I τ)
    (hI : IntegrableOn I (Ici 0)) (hI1 : ∫ τ in Ici 0, I τ = 1) :
    (∫ τ in Ici 0, cdf μ τ * I τ) ∈ Icc (0 : ℝ) 1 ∧
      ∫ τ in Ici 0, (1 - cdf μ τ) * I τ = 1 - ∫ τ in Ici 0, cdf μ τ * I τ := by
  have hFI := integrableOn_cdf_mul μ hI
  refine ⟨⟨setIntegral_nonneg measurableSet_Ici fun τ hτ =>
      mul_nonneg (cdf_nonneg μ τ) (hI0 τ hτ), ?_⟩, ?_⟩
  · exact (setIntegral_mono_on hFI hI measurableSet_Ici fun τ hτ =>
      mul_le_of_le_one_left (hI0 τ hτ) (cdf_le_one μ τ)).trans hI1.le
  · have h : ∫ τ in Ici 0, (1 - cdf μ τ) * I τ = ∫ τ in Ici 0, (I τ - cdf μ τ * I τ) :=
      integral_congr_ae (ae_of_all _ fun τ => by ring)
    rw [h, integral_sub hI hFI, hI1]

/-- The law on `[0, ∞)` with a probability density `I`. -/
private noncomputable def densityLaw (I : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ici 0)).withDensity fun τ => ENNReal.ofReal (I τ)

private theorem densityLaw_facts {I : ℝ → ℝ} (hI0 : ∀ τ ∈ Ici (0 : ℝ), 0 ≤ I τ)
    (hI : IntegrableOn I (Ici 0)) (hI1 : ∫ τ in Ici 0, I τ = 1) :
    IsProbabilityMeasure (densityLaw I) ∧
      (∀ t, (densityLaw I).real (Iic t) = ∫ τ in Icc 0 t, I τ) ∧
      ∀ g : ℝ → ℝ, ∫ τ, g τ ∂(densityLaw I) = ∫ τ in Ici 0, I τ * g τ := by
  have hae : 0 ≤ᵐ[volume.restrict (Ici 0)] I :=
    (ae_restrict_iff' measurableSet_Ici).2 (ae_of_all _ hI0)
  refine ⟨⟨?_⟩, fun t => ?_, fun g => ?_⟩
  · rw [densityLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hI hae, hI1, ENNReal.ofReal_one]
  · have hIt : IntegrableOn I (Icc 0 t) := hI.mono_set Icc_subset_Ici_self
    have haet : 0 ≤ᵐ[volume.restrict (Icc 0 t)] I :=
      (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun τ hτ => hI0 τ hτ.1)
    rw [measureReal_def, densityLaw, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, inter_comm, Ici_inter_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hIt haet,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae haet)]
  · rw [densityLaw, integral_withDensity_eq_integral_toReal_smul₀
      hI.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (hae.mono fun τ hτ => ?_)
    simp only [ENNReal.toReal_ofReal hτ, smul_eq_mul]

/-- First-order stochastic dominance of the infectiousness profile raises `∫ F · I`. -/
private theorem integral_cdf_mul_le_of_dominates (μ : Measure ℝ) {I J : ℝ → ℝ}
    (hI0 : ∀ τ ∈ Ici (0 : ℝ), 0 ≤ I τ) (hI : IntegrableOn I (Ici 0))
    (hI1 : ∫ τ in Ici 0, I τ = 1) (hJ0 : ∀ τ ∈ Ici (0 : ℝ), 0 ≤ J τ)
    (hJ : IntegrableOn J (Ici 0)) (hJ1 : ∫ τ in Ici 0, J τ = 1)
    (hdom : ∀ t, ∫ τ in Icc 0 t, J τ ≤ ∫ τ in Icc 0 t, I τ) :
    ∫ τ in Ici 0, cdf μ τ * I τ ≤ ∫ τ in Ici 0, cdf μ τ * J τ := by
  obtain ⟨hPI, hcdfI, hintI⟩ := densityLaw_facts hI0 hI hI1
  obtain ⟨hPJ, hcdfJ, hintJ⟩ := densityLaw_facts hJ0 hJ hJ1
  have hst : (densityLaw I).IsStochasticallyDominated (densityLaw J) :=
    Measure.isStochasticallyDominated_iff_cdf_le.2 fun t => by
      rw [cdf_eq_real, cdf_eq_real, hcdfI, hcdfJ]
      exact hdom t
  have hmeas : Measurable (cdf μ) := (monotone_cdf μ).measurable
  have hle := hst.integral_le hmeas (monotone_cdf μ)
    (Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ (norm_cdf_le_one μ)))
    (Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ (norm_cdf_le_one μ)))
  rw [hintI, hintJ] at hle
  simpa only [mul_comm] using hle

/-- **Decomposition of transmission into presymptomatic, symptomatic and never-symptomatic
contributions.** Let a fraction `p ∈ [0, 1]` of infections never become symptomatic and transmit
with relative infectiousness `r ≥ 0` compared with infections that become symptomatic. For
symptomatic infections let `μ` be the law of the incubation period, with distribution function
`F = cdf μ`, and `I` a probability density on `[0, ∞)` describing infectiousness by time since
infection, independent of the incubation period. Write `T_ns = p r / (p r + 1 - p)` (read with
Lean's `0 / 0 = 0`: at `p = 1`, `r = 0`, where no infection transmits, `T_ns = 0`, so item 1
then reads `T_s + T_ps = 1` although there are no symptomatic infections),
`T_s = (1 - T_ns) ∫₀^∞ F(τ) I(τ) dτ` and `T_ps = (1 - T_ns) ∫₀^∞ (1 - F(τ)) I(τ) dτ` for the shares
of all transmission due to never-symptomatic infections, to symptomatic infections after onset
and before onset (`neverSymptomaticShare`, `symptomaticShare`, `presymptomaticShare`). Then:

1. `T_ns + T_s + T_ps = 1`, with each term in `[0, 1]`.
2. `T_ns` is monotone in `p` on `[0, 1]` and in `r` on `[0, ∞)`; with `p = 0.3` and `r = 0.75`,
   `T_ns = 9 / 37`, which is within `0.005` of `0.24`.
3. If the infectiousness profile is shifted later, that is, replaced by a probability density `J`
   on `[0, ∞)` that first-order stochastically dominates `I` (`∫_{[0, t]} J ≤ ∫_{[0, t]} I` for
   every `t`), then `T_s` does not decrease and `T_ps` does not increase.
4. (Isolation ceiling.) Isolation of symptomatic cases from their onset, with no other measure,
   blocking any proportion `e τ u ∈ [0, 1]` of the transmission at time `τ ≥ 0` since infection
   of a case whose symptoms began at time `u ≤ τ` (`isolationPreventedShare`; immediate and
   complete isolation at onset is `e = 1`), prevents at most the share `T_s` of transmission, and
   at least `T_ns + T_ps` remains.

Source: M. A. Johansson, T. M. Quandelacy, S. Kada, P. V. Prasad, M. Steele, J. T. Brooks et al.,
"SARS-CoV-2 transmission from people without COVID-19 symptoms", JAMA Network Open 4 (2021)
e2035057, Methods (the formula for `T_ns` and the daily proportion `(1 - T_ns) F(t) I(t)` of
transmission after onset; the source prints the one before onset as `1 - T_s(t) - T_ns`), Methods
and Results (the baseline `p = 0.3`, `r = 0.75` giving about 24%), Results (the effect of an
earlier or later infectiousness peak) and the legend of Figure 1 (the share from symptomatic
individuals as the most that immediate isolation of all symptomatic cases can control); derived
here: the reading `(1 - T_ns) (1 - F(t)) I(t)` of the daily share before onset, the integrated
shares and items 1 to 4 as stated, including the exact value `9 / 37`. -/
theorem transmission_decomposition (μ : Measure ℝ) [IsProbabilityMeasure μ] {p r : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) (I : ℝ → ℝ) (hI0 : ∀ τ ∈ Ici (0 : ℝ), 0 ≤ I τ)
    (hI1 : ∫ τ in Ici 0, I τ = 1) :
    (neverSymptomaticShare p r + symptomaticShare p r (cdf μ) I +
          presymptomaticShare p r (cdf μ) I = 1 ∧
        neverSymptomaticShare p r ∈ Icc (0 : ℝ) 1 ∧
        symptomaticShare p r (cdf μ) I ∈ Icc (0 : ℝ) 1 ∧
        presymptomaticShare p r (cdf μ) I ∈ Icc (0 : ℝ) 1) ∧
      (MonotoneOn (fun q => neverSymptomaticShare q r) (Icc 0 1) ∧
        MonotoneOn (neverSymptomaticShare p) (Ici 0) ∧
        neverSymptomaticShare (3 / 10) (3 / 4) = 9 / 37 ∧
        |neverSymptomaticShare (3 / 10) (3 / 4) - 0.24| < 0.005) ∧
      (∀ J : ℝ → ℝ, (∀ τ ∈ Ici (0 : ℝ), 0 ≤ J τ) → ∫ τ in Ici 0, J τ = 1 →
        (∀ t, ∫ τ in Icc 0 t, J τ ≤ ∫ τ in Icc 0 t, I τ) →
        symptomaticShare p r (cdf μ) I ≤ symptomaticShare p r (cdf μ) J ∧
          presymptomaticShare p r (cdf μ) J ≤ presymptomaticShare p r (cdf μ) I) ∧
      ∀ e : ℝ → ℝ → ℝ, (∀ τ ∈ Ici (0 : ℝ), ∀ u ∈ Iic τ, e τ u ∈ Icc (0 : ℝ) 1) →
        isolationPreventedShare p r μ I e ≤ symptomaticShare p r (cdf μ) I ∧
          neverSymptomaticShare p r + presymptomaticShare p r (cdf μ) I ≤
            1 - isolationPreventedShare p r μ I e := by
  have hI : IntegrableOn I (Ici 0) := integrable_of_integral_eq_one hI1
  have hT := neverSymptomaticShare_mem_Icc hp hr
  have h1T : 0 ≤ 1 - neverSymptomaticShare p r := sub_nonneg.2 hT.2
  obtain ⟨⟨hA0, hA1⟩, hB⟩ := integral_cdf_mul μ hI0 hI hI1
  have hsum : neverSymptomaticShare p r + symptomaticShare p r (cdf μ) I +
      presymptomaticShare p r (cdf μ) I = 1 := by
    rw [symptomaticShare, presymptomaticShare, hB]
    ring
  refine ⟨⟨hsum, hT, ⟨mul_nonneg h1T hA0, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (mul_le_of_le_one_left hA0 (by linarith [hT.1])).trans hA1
  · rw [presymptomaticShare, hB]
    exact mul_nonneg h1T (by linarith)
  · rw [presymptomaticShare, hB]
    exact (mul_le_of_le_one_left (by linarith) (by linarith [hT.1])).trans (by linarith)
  · exact monotoneOn_neverSymptomaticShare_left hr
  · exact monotoneOn_neverSymptomaticShare_right hp
  · exact neverSymptomaticShare_baseline
  · rw [neverSymptomaticShare_baseline, abs_lt]
    constructor <;> norm_num
  · intro J hJ0 hJ1 hdom
    have hJ : IntegrableOn J (Ici 0) := integrable_of_integral_eq_one hJ1
    have hle := integral_cdf_mul_le_of_dominates μ hI0 hI hI1 hJ0 hJ hJ1 hdom
    obtain ⟨_, hBJ⟩ := integral_cdf_mul μ hJ0 hJ hJ1
    refine ⟨mul_le_mul_of_nonneg_left hle h1T, ?_⟩
    rw [presymptomaticShare, presymptomaticShare, hB, hBJ]
    exact mul_le_mul_of_nonneg_left (by linarith) h1T
  · intro e he
    have hle : isolationPreventedShare p r μ I e ≤ symptomaticShare p r (cdf μ) I := by
      refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg ?_
        (integrableOn_cdf_mul μ hI) ?_) h1T
      · refine (ae_restrict_iff' measurableSet_Ici).2 (ae_of_all _ fun τ hτ => ?_)
        exact mul_nonneg (setIntegral_nonneg measurableSet_Iic fun u hu => (he τ hτ u hu).1)
          (hI0 τ hτ)
      · refine (ae_restrict_iff' measurableSet_Ici).2 (ae_of_all _ fun τ hτ => ?_)
        refine mul_le_mul_of_nonneg_right ?_ (hI0 τ hτ)
        calc ∫ u in Iic τ, e τ u ∂μ ≤ ∫ _ in Iic τ, (1 : ℝ) ∂μ :=
              integral_mono_of_nonneg
                ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun u hu => (he τ hτ u hu).1))
                (integrable_const 1)
                ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun u hu => (he τ hτ u hu).2))
          _ = cdf μ τ := by rw [setIntegral_const, smul_eq_mul, mul_one, cdf_eq_real]
    exact ⟨hle, by linarith⟩

end Domains.Biology.Epidemiology.TransmissionBySymptomStatus
