/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.Fisher
public import Domains.Biology.ShapeConformationalRatio.Convolution
public import MathlibExt.Probability.Statistics.FisherInformation
public import Mathlib.Probability.Distributions.Exponential

/-! # SHAPE reactivity densities -/

@[expose] public section

namespace WantedExt.Biology.ShapeConformationalRatioWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.Statistics.FisherInformation

noncomputable def unpairedDensity (x : ℝ) : ℝ := exponentialPDFReal 1.46797 x

/-- The empirical center-paired GEV law, with its support restriction. -/
noncomputable def pairedDensity (x : ℝ) : ℝ :=
  let t := 1 + (0.762581 : ℝ) * ((x - 0.0395857) / 0.0492536)
  if 0 < t then
    (1 / (0.0492536 : ℝ)) * t ^ (-1 - 1 / (0.762581 : ℝ)) *
      Real.exp (-(t ^ (-(1 / (0.762581 : ℝ)))))
  else 0

/-- For `0 < p < 1`, the weighted convolution
`x ↦ ∫ y, unpairedDensity (y / p) * pairedDensity ((x - y) / (1 - p)) / (p * (1 - p))`
of the rescaled unpaired and center-paired densities; zero for `p` outside `(0, 1)`. -/
noncomputable def shapeDensity (p x : ℝ) : ℝ :=
  if p ∈ Set.Ioo (0 : ℝ) 1 then
    ∫ y : ℝ, unpairedDensity (y / p) * pairedDensity ((x - y) / (1 - p)) /
      (p * (1 - p))
  else 0

end WantedExt.Biology.ShapeConformationalRatioWanted

namespace Domains.Biology.ShapeConformationalRatio

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.ShapeConformationalRatioWanted
open Domains.Biology.ShapeConformationalRatio.GevCore
open MathlibExt.Probability.Statistics.FisherInformation

theorem unpairedDensity_eq : unpairedDensity = exponentialPDFReal (1.46797 : ℝ) := rfl

theorem gev_pow_eq' {ξ t : ℝ} (hξ : 0 < ξ) (ht : 0 < t) :
    t ^ (-1 - 1 / ξ) = (t ^ (-(1 / ξ))) ^ (1 + ξ) := by
  rw [← gev_pow_eq hξ ht]; congr 1; ring

theorem pairedDensity_eq : pairedDensity = gev (0.762581 : ℝ) 0.0492536 0.0395857 := by
  funext x
  unfold pairedDensity gev gc
  dsimp only
  have e : (0.762581 : ℝ) / 0.0492536 * x + (1 - 0.762581 * 0.0395857 / 0.0492536) =
      1 + 0.762581 * ((x - 0.0395857) / 0.0492536) := by ring
  rw [e]
  split_ifs with h
  · rw [gev_pow_eq' (by norm_num) h]; ring
  · simp

theorem shapeDensity_eq_fam {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    shapeDensity q x = fam (1.46797 : ℝ) 0.762581 0.0492536 0.0395857 q x := by
  unfold shapeDensity fam Hq
  rw [ite_eq_left hq]
  have hq0 := hq.1
  have hq1 : 0 < 1 - q := by linarith [hq.2]
  have h := Measure.integral_comp_mul_left
    (fun y : ℝ => unpairedDensity (y / q) * pairedDensity ((x - y) / (1 - q)) / (q * (1 - q))) q
  have h2 : ∫ y : ℝ, unpairedDensity (y / q) * pairedDensity ((x - y) / (1 - q)) / (q * (1 - q)) =
      q * ∫ s : ℝ, unpairedDensity (q * s / q) * pairedDensity ((x - q * s) / (1 - q)) /
        (q * (1 - q)) := by
    rw [h, abs_of_pos (inv_pos.2 hq0), smul_eq_mul]; field_simp
  rw [h2, ← integral_const_mul]
  congr 1; funext s
  rw [pairedDensity_eq, unpairedDensity_eq, mul_div_cancel_left₀ _ hq0.ne']
  field_simp


theorem measurable_unpairedDensity : Measurable unpairedDensity :=
  measurable_exponentialPDFReal _

theorem unpairedDensity_nonneg (x : ℝ) : 0 ≤ unpairedDensity x :=
  exponentialPDFReal_nonneg (by norm_num) x

theorem measurable_pairedDensity : Measurable pairedDensity := by
  rw [pairedDensity_eq]; exact measurable_gev (by norm_num)

theorem pairedDensity_nonneg (x : ℝ) : 0 ≤ pairedDensity x := by
  rw [pairedDensity_eq]; exact gev_nonneg (by norm_num) x

theorem pairedDensity_le (x : ℝ) : pairedDensity x ≤ 25 / 0.0492536 := by
  rw [pairedDensity_eq]
  exact (le_abs_self _).trans (abs_gev_le (by norm_num) (by norm_num) (by norm_num) x)

theorem shape_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ X₂ : Ω → ℝ} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (h₁ : HasLaw X₁ (lawOf volume (fun _ : ℝ => unpairedDensity) 0) P)
    (h₂ : HasLaw X₂ (lawOf volume (fun _ : ℝ => pairedDensity) 0) P)
    (hi : IndepFun X₁ X₂ P) :
    HasLaw (fun ω => p * X₁ ω + (1 - p) * X₂ ω) (lawOf volume shapeDensity p) P := by
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have h₁' := hasLaw_mul_left_withDensity measurable_unpairedDensity hp.1 h₁
  have h₂' := hasLaw_mul_left_withDensity measurable_pairedDensity hp1 h₂
  set a : ℝ → ℝ := fun y => unpairedDensity (y / p) / p with ha
  set b : ℝ → ℝ := fun y => pairedDensity (y / (1 - p)) / (1 - p) with hb
  have ham : Measurable a := (measurable_unpairedDensity.comp (measurable_id.div_const
      p)).div_const p
  have hbm : Measurable b := (measurable_pairedDensity.comp (measurable_id.div_const _)).div_const _
  have ha0 : ∀ y, 0 ≤ a y := fun y => div_nonneg (unpairedDensity_nonneg _) hp.1.le
  have hb0 : ∀ y, 0 ≤ b y := fun y => div_nonneg (pairedDensity_nonneg _) hp1.le
  have hai : Integrable a := integrable_of_hasLaw_withDensity (P := P) ham ha0 h₁'
  have hindep : IndepFun (fun ω => p * X₁ ω) (fun ω => (1 - p) * X₂ ω) P :=
    hi.comp (measurable_const_mul p) (measurable_const_mul (1 - p))
  have h := hasLaw_add_withDensity ham hbm h₁' h₂' hindep
  have hfun : (fun x => ∫⁻ y, ENNReal.ofReal (a y) * ENNReal.ofReal (b (x - y))) =
      fun x => ENNReal.ofReal (shapeDensity p x) := by
    funext x
    have hint : Integrable (fun y => a y * b (x - y)) := by
      refine Integrable.mono' (hai.mul_const (25 / 0.0492536 / (1 - p)))
        (by fun_prop) (Eventually.of_forall fun y => ?_)
      have hbb : b (x - y) ≤ 25 / 0.0492536 / (1 - p) := by
        simp only [hb]
        exact div_le_div_of_nonneg_right (pairedDensity_le _) hp1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha0 y) (hb0 _))]
      exact mul_le_mul_of_nonneg_left hbb (ha0 y)
    have hnn : 0 ≤ᵐ[volume] fun y => a y * b (x - y) :=
      Eventually.of_forall fun y => mul_nonneg (ha0 y) (hb0 _)
    simp_rw [← ENNReal.ofReal_mul (ha0 _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, shapeDensity, ite_eq_left hp]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [ha, hb]
    field_simp
  unfold lawOf
  rw [hfun] at h
  exact h


theorem shapeDensity_nonneg (p x : ℝ) : 0 ≤ shapeDensity p x := by
  unfold shapeDensity
  split_ifs with hp
  · apply integral_nonneg
    intro y
    exact div_nonneg
      (mul_nonneg (unpairedDensity_nonneg _) (pairedDensity_nonneg _))
      (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))
  · exact le_rfl

theorem measurable_shapeDensity {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Measurable (shapeDensity p) := by
  have : shapeDensity p = fam (1.46797 : ℝ) 0.762581 0.0492536 0.0395857 p := by
    funext x; exact shapeDensity_eq_fam hp x
  rw [this]; exact measurable_fam (by norm_num) p

theorem isProbabilityMeasure_unpaired :
    IsProbabilityMeasure (lawOf volume (fun _ : ℝ => unpairedDensity) 0) := by
  refine ⟨?_⟩
  unfold lawOf
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_exponentialPDF_eq_one (r := (1.46797 : ℝ)) (by norm_num)

theorem isProbabilityMeasure_paired :
    IsProbabilityMeasure (lawOf volume (fun _ : ℝ => pairedDensity) 0) := by
  refine ⟨?_⟩
  unfold lawOf
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [pairedDensity_eq]
  have hi := integrable_gev (ξ := (0.762581 : ℝ)) (σ := 0.0492536) (μ := 0.0395857)
    (by norm_num) (by norm_num) (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (gev_nonneg (by norm_num))),
    integral_gev (by norm_num) (by norm_num) (by norm_num)]
  simp

theorem shapeLaw_isProbabilityMeasure {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (lawOf volume shapeDensity p) := by
  have := isProbabilityMeasure_unpaired
  have := isProbabilityMeasure_paired
  let P : Measure (ℝ × ℝ) :=
    (lawOf volume (fun _ : ℝ => unpairedDensity) 0).prod
      (lawOf volume (fun _ : ℝ => pairedDensity) 0)
  have hP : IsProbabilityMeasure P := inferInstance
  have h₁ : HasLaw (fun ω : ℝ × ℝ => ω.1) (lawOf volume (fun _ : ℝ => unpairedDensity) 0) P :=
    measurePreserving_fst.hasLaw
  have h₂ : HasLaw (fun ω : ℝ × ℝ => ω.2) (lawOf volume (fun _ : ℝ => pairedDensity) 0) P :=
    measurePreserving_snd.hasLaw
  have hi : IndepFun (fun ω : ℝ × ℝ => ω.1) (fun ω : ℝ × ℝ => ω.2) P :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have h := shape_hasLaw hp h₁ h₂ hi
  exact h.isProbabilityMeasure_iff.1 hP

theorem integrable_shapeDensity {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (shapeDensity p) := by
  have := shapeLaw_isProbabilityMeasure hp
  refine ⟨(measurable_shapeDensity hp).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (shapeDensity_nonneg p))]
  have h := measure_univ (μ := lawOf volume shapeDensity p)
  unfold lawOf at h
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [h]; exact ENNReal.one_lt_top

theorem integral_shapeDensity {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ x, shapeDensity p x = 1 := by
  have := shapeLaw_isProbabilityMeasure hp
  have h := measure_univ (μ := lawOf volume shapeDensity p)
  unfold lawOf at h
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_shapeDensity hp)
      (Eventually.of_forall (shapeDensity_nonneg p))] at h
  have := (ENNReal.ofReal_eq_one).1 h
  exact this

end Domains.Biology.ShapeConformationalRatio
