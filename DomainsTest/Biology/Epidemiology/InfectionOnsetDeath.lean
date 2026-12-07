/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.InfectionOnsetDeath
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Tests of the infection–onset–death convolution: two epidemics that satisfy every hypothesis
of `infection_onset_death_convolution`, with exponential incubation and onset-to-death delays of
mean one day.

* An epidemic growing at rate `r = 1`, with infection incidence `e^t`: the onset incidence is the
  exponential `e^t / 4`, the death-to-case ratios are `sCFR / 2`, half the symptomatic case
  fatality risk, the gamma clause gives `M_od(-1) = 1 / 2`, and with one case in ten confirmed
  the crude ratio of deaths to confirmed cases is `5 sCFR`.
* A completed epidemic, with infection incidence the exponential density: there are `Psym`
  cases in all, and the ratio of cumulative deaths to cases tends to `sCFR`. -/

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Convolution ENNReal Topology
open Domains.Biology.Epidemiology.InfectionOnsetDeath

namespace DomainsTest.Biology.Epidemiology.InfectionOnsetDeath

/-! The exponential density with rate `1`, the gamma density with shape `1` and rate `1`. -/

lemma gammaPDFReal_one_one {u : ℝ} (hu : 0 ≤ u) : gammaPDFReal 1 1 u = exp (-u) := by
  simp [gammaPDFReal, hu]

lemma gammaPDFReal_one_one_of_neg {u : ℝ} (hu : u < 0) : gammaPDFReal 1 1 u = 0 := by
  simp [gammaPDFReal, not_le.2 hu]

lemma integral_gammaPDFReal_one_one : ∫ u, gammaPDFReal 1 1 u = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (gammaPDFReal_nonneg one_pos one_pos))
    (measurable_gammaPDFReal 1 1).aestronglyMeasurable]
  change (∫⁻ u, gammaPDF 1 1 u).toReal = 1
  rw [lintegral_gammaPDF_eq_one one_pos one_pos, ENNReal.toReal_one]

lemma integrable_gammaPDFReal_one_one : Integrable (gammaPDFReal 1 1) :=
  Integrable.of_integral_ne_zero (by rw [integral_gammaPDFReal_one_one]; exact one_ne_zero)

/-! ### An epidemic growing at rate `1`

Infections `Ainf t = e^t`, `Psym = 1/2`, `sCFR = 1/50`. -/

noncomputable def AinfG (t : ℝ) : ℝ := exp t

noncomputable def AonG (t : ℝ) : ℝ := 1 / 2 * ∫ u in Ioi 0, AinfG (t - u) * gammaPDFReal 1 1 u

noncomputable def AdG (t : ℝ) : ℝ := 1 / 50 * ∫ u in Ioi 0, AonG (t - u) * gammaPDFReal 1 1 u

noncomputable def ΩG (t : ℝ) : ℝ := ∫ s in Iic t, AonG s

noncomputable def DG (t : ℝ) : ℝ := ∫ s in Iic t, AdG s

noncomputable def MG (s : ℝ) : ℝ := ∫ u in Ioi 0, exp (s * u) * gammaPDFReal 1 1 u

-- The onset incidence is the exponential `e^t / 4`: half of the infections become cases, and an
-- exponential incubation period of mean `1` divides the incidence by `1 + r = 2`.
lemma AonG_eq (t : ℝ) : AonG t = 1 / 4 * exp (1 * t) := by
  have h : ∫ u in Ioi 0, AinfG (t - u) * gammaPDFReal 1 1 u =
      ∫ u in Ioi 0, exp t * exp (-2 * u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [AinfG, gammaPDFReal_one_one (le_of_lt hu), ← exp_add, ← exp_add]
    ring_nf
  rw [AonG, h, integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0)]
  norm_num
  ring

lemma lintegral_G_lt_top :
    ∫⁻ u in Ioi 0, ENNReal.ofReal (exp (-1 * u) * gammaPDFReal 1 1 u) < ∞ := by
  refine Integrable.lintegral_lt_top (integrable_gammaPDFReal_one_one.integrableOn.mono' ?_ ?_)
  · exact ((continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
      (measurable_gammaPDFReal 1 1).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le,
      Real.norm_of_nonneg (gammaPDFReal_nonneg one_pos one_pos u)]
    refine mul_le_of_le_one_left (gammaPDFReal_nonneg one_pos one_pos u) ?_
    exact exp_le_one_iff.2 (by nlinarith [mem_Ioi.1 hu])

-- Deaths per onset, and cumulative deaths per case, are `sCFR M_od(-1) = 1/100`, half the
-- symptomatic case fatality risk `1/50`: the gamma clause with shape `1` and rate `1` gives
-- `M_od(-1) = (1 + 1)⁻¹`. With one case in ten confirmed, the crude ratio of deaths to confirmed
-- cases is `sCFR M_od(-1) / ε = 1/10`, five times the symptomatic case fatality risk.
example : MG (-1) = 1 / 2 ∧ (∀ t, AdG t / AonG t = 1 / 100) ∧ (∀ t, DG t / ΩG t = 1 / 100) ∧
    MG (-1) < 1 ∧ 1 / 50 * MG (-1) < 1 / 50 ∧ (∀ t, AdG t / (1 / 10 * AonG t) = 1 / 10) ∧
    ∀ t, DG t / (1 / 10 * ΩG t) = 1 / 10 := by
  obtain ⟨-, h2, h3⟩ := infection_onset_death_convolution (Ainf := AinfG)
    (fInc := gammaPDFReal 1 1) (fOd := gammaPDFReal 1 1) (Aon := AonG) (Ad := AdG) (Ω := ΩG)
    (D := DG) (M := MG) (Psym := 1 / 2) (sCFR := 1 / 50) (fun t => (exp_pos t).le)
    continuous_exp.aestronglyMeasurable (by norm_num) (gammaPDFReal_nonneg one_pos one_pos)
    (fun _ => gammaPDFReal_one_one_of_neg) integral_gammaPDFReal_one_one
    (gammaPDFReal_nonneg one_pos one_pos) (fun _ => gammaPDFReal_one_one_of_neg)
    integral_gammaPDFReal_one_one (by norm_num) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hinst, hcum, hgam⟩ := h2 (1 / 4) 1 (by norm_num) AonG_eq lintegral_G_lt_top
  obtain ⟨hcum', hlt, -, hstrict⟩ := hcum one_pos
  obtain ⟨-, hconf⟩ := h3 (1 / 10) (by norm_num)
  obtain ⟨hconf_inst, hconf_cum⟩ := hconf (1 / 4) 1 (by norm_num) AonG_eq lintegral_G_lt_top
  have hM : MG (-1) = 1 / 2 := by
    rw [hgam 1 1 one_pos one_pos rfl]
    norm_num [Real.rpow_neg_one]
  refine ⟨hM, fun t => ?_, fun t => ?_, hlt, hstrict (by norm_num), fun t => ?_, fun t => ?_⟩
  · rw [hinst t, hM]; norm_num
  · rw [hcum' t, hM]; norm_num
  · rw [hconf_inst t, hM]; norm_num
  · rw [(hconf_cum one_pos).1 t, hM]; norm_num

/-! ### A completed epidemic

Infections `Ainf = γ_{1,1}`, one infection in all, `Psym = 1/2`, `sCFR = 1/50`. -/

noncomputable def AonC (t : ℝ) : ℝ :=
  1 / 2 * ∫ u in Ioi 0, gammaPDFReal 1 1 (t - u) * gammaPDFReal 1 1 u

noncomputable def AdC (t : ℝ) : ℝ := 1 / 50 * ∫ u in Ioi 0, AonC (t - u) * gammaPDFReal 1 1 u

noncomputable def ΩC (t : ℝ) : ℝ := ∫ s in Iic t, AonC s

noncomputable def DC (t : ℝ) : ℝ := ∫ s in Iic t, AdC s

noncomputable def MC (s : ℝ) : ℝ := ∫ u in Ioi 0, exp (s * u) * gammaPDFReal 1 1 u

-- The onset incidence is half the convolution `γ_{1,1} ⋆ γ_{1,1}`.
lemma AonC_eq : AonC = fun t => 1 / 2 *
    (gammaPDFReal 1 1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gammaPDFReal 1 1) t := by
  funext t
  rw [AonC, convolution_def, setIntegral_congr_set Ioi_ae_eq_Ici,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]
  · intro u hu
    simp [gammaPDFReal_one_one_of_neg (show u < 0 by simpa using hu)]

lemma integrable_AonC : Integrable AonC := by
  rw [AonC_eq]
  exact (integrable_gammaPDFReal_one_one.integrable_convolution _
    integrable_gammaPDFReal_one_one).const_mul _

-- There are `Psym = 1/2` cases in all.
lemma integral_AonC : ∫ t, AonC t = 1 / 2 := by
  rw [AonC_eq, integral_const_mul, integral_convolution _ integrable_gammaPDFReal_one_one
    integrable_gammaPDFReal_one_one]
  simp [integral_gammaPDFReal_one_one]

-- The cumulative cases tend to `1/2` and the cumulative deaths to `sCFR / 2 = 1/100`, and the
-- final ratio of deaths to cases is the symptomatic case fatality risk `1/50`.
example : Tendsto ΩC atTop (𝓝 (1 / 2)) ∧ Tendsto DC atTop (𝓝 (1 / 100)) ∧
    Tendsto (fun t => DC t / ΩC t) atTop (𝓝 (1 / 50)) := by
  obtain ⟨h1, -, -⟩ := infection_onset_death_convolution (Ainf := gammaPDFReal 1 1)
    (fInc := gammaPDFReal 1 1) (fOd := gammaPDFReal 1 1) (Aon := AonC) (Ad := AdC) (Ω := ΩC)
    (D := DC) (M := MC) (Psym := 1 / 2) (sCFR := 1 / 50) (gammaPDFReal_nonneg one_pos one_pos)
    (measurable_gammaPDFReal 1 1).aestronglyMeasurable (by norm_num)
    (gammaPDFReal_nonneg one_pos one_pos) (fun _ => gammaPDFReal_one_one_of_neg)
    integral_gammaPDFReal_one_one (gammaPDFReal_nonneg one_pos one_pos)
    (fun _ => gammaPDFReal_one_one_of_neg) integral_gammaPDFReal_one_one (by norm_num)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨-, -, hΩ, hD, hratio⟩ := h1 integrable_AonC.lintegral_lt_top
  rw [integral_AonC] at hΩ hD hratio
  refine ⟨hΩ, by norm_num at hD; exact hD, hratio (by norm_num)⟩

end DomainsTest.Biology.Epidemiology.InfectionOnsetDeath
