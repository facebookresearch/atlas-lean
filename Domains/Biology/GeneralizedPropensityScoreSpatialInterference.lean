/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Tactic.Linarith

/-!
# Generalized propensity scores under spatial interference

`WantedExt.Biology.GeneralizedPropensityScoreSpatialInterferenceWanted.spatialExposure`
defines the direct and spillover exposure pair.
`WantedExt.Biology.GeneralizedPropensityScoreSpatialInterferenceWanted.ScoreIdentifies`
expresses balancing, common conditional means, and uniqueness of regression slopes.

## Main results

* [`WantedExt.Biology.GeneralizedPropensityScoreSpatialInterferenceWanted.generalizedPropensityScore_spatialInterference`](https://doi.org/10.1111/biom.13745)
  states identification for the conditional exposure law and its parameter representation.

The private proof steps for balancing, conditional means, and slope uniqueness are:

WantedExt.Biology.GeneralizedPropensityScoreSpatialInterferenceWanted.coarsen_independence
WantedExt.Biology.GeneralizedPropensityScoreSpatialInterferenceWanted.score_preserves_probabilities
WantedExt.Biology.GeneralizedPropensityScoreSpatialInterferenceWanted.independent_conditional_mean
WantedExt.Biology.GeneralizedPropensityScoreSpatialInterferenceWanted.independent_error_mean
WantedExt.Biology.GeneralizedPropensityScoreSpatialInterferenceWanted.additive_conditional_mean
WantedExt.Biology.GeneralizedPropensityScoreSpatialInterferenceWanted.affine_fiber_null
WantedExt.Biology.GeneralizedPropensityScoreSpatialInterferenceWanted.affine_coefficients_zero
WantedExt.Biology.GeneralizedPropensityScoreSpatialInterferenceWanted.score_identifies_of_law

Source: A. Giffin, B. J. Reich, S. Yang et al., "Generalized propensity score
approach to causal inference with spatial interference", Biometrics (2022),
https://doi.org/10.1111/biom.13745, assumptions 1–5, equations (1)–(3),
Theorem 1 and Corollary 1.
-/

@[expose] public section

namespace WantedExt.Biology.GeneralizedPropensityScoreSpatialInterferenceWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Direct exposure and the kernel-weighted integral over other locations.
`F` is a measurable space of exposure fields, with evaluation map `field`. -/
noncomputable def spatialExposure {D F : Type*} [MetricSpace D] [MeasurableSpace D]
    (ν : Measure D) (kernel : ℝ → ℝ) (field : F → D → ℝ) (s : D)
    (a : F) : ℝ × ℝ :=
  (field a s, ∫ t in {t | t ≠ s}, kernel (dist s t) * field a t ∂ν)

/-- Balancing, a common conditional-mean version, and uniqueness of the two
regression slopes after adjustment for a score. The mean version is evaluated
at any fixed exposure pair for potential outcomes and at the realized pair
for observed outcomes. -/
def ScoreIdentifies {Ω S : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace S] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Ω → ℝ × ℝ) (potential : (ℝ × ℝ) → Ω → ℝ) (Y : Ω → ℝ)
    (β₀ δ₁ δ₂ : ℝ) (score : Ω → S) (hscore : Measurable score) : Prop :=
  (∀ a, CondIndepFun (MeasurableSpace.comap score inferInstance)
    hscore.comap_le (potential a) E μ) ∧
  ∃ mean : S × (ℝ × ℝ) → ℝ, Measurable mean ∧
    (∀ a, μ[potential a | MeasurableSpace.comap score inferInstance] =ᵐ[μ]
      fun ω => mean (score ω, a)) ∧
    (μ[Y | MeasurableSpace.comap (fun ω => (score ω, E ω)) inferInstance] =ᵐ[μ]
      fun ω => mean (score ω, E ω)) ∧
    (∃ adjustment : S → ℝ, Measurable adjustment ∧
      ∀ g a, mean (g, a) = β₀ + δ₁ * a.1 + δ₂ * a.2 + adjustment g) ∧
    (∀ (b₁ b₂ : ℝ) (adjustment : S → ℝ), Measurable adjustment →
      (μ[Y | MeasurableSpace.comap (fun ω => (score ω, E ω)) inferInstance] =ᵐ[μ]
        fun ω => β₀ + b₁ * (E ω).1 + b₂ * (E ω).2 + adjustment (score ω)) →
      b₁ = δ₁ ∧ b₂ = δ₂)

private theorem coarsen_independence {Ω B T : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace B] [MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m n : MeasurableSpace Ω)
    (hmn : m ≤ n) (hn : n ≤ mΩ) (U : Ω → B) (V : Ω → T)
    (hU : @Measurable _ _ mΩ _ U) (hV : @Measurable _ _ mΩ _ V) (hind : CondIndepFun n hn U V μ)
    (hprob : ∀ t, MeasurableSet t → μ⟦V ⁻¹' t | n⟧ =ᵐ[μ] μ⟦V ⁻¹' t | m⟧) :
    CondIndepFun m (hmn.trans hn) U V μ := by
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul (mΩ := mΩ) hU hV]
  intro s t hs ht
  have hi := (condIndepFun_iff_condExp_inter_preimage_eq_mul (mΩ := mΩ) hU hV).mp hind s t hs ht
  have hj : μ⟦U ⁻¹' s ∩ V ⁻¹' t | n⟧ =ᵐ[μ]
      (μ⟦U ⁻¹' s | n⟧) * (μ⟦V ⁻¹' t | m⟧) := by
    filter_upwards [hi, hprob t ht] with ω hiω hpω
    exact hiω.trans (congrArg (fun z => (μ⟦U ⁻¹' s | n⟧) ω * z) hpω)
  have hpint : Integrable ((μ⟦U ⁻¹' s | n⟧) * (μ⟦V ⁻¹' t | m⟧)) μ :=
    integrable_condExp.congr hj
  have hpull := condExp_mul_of_stronglyMeasurable_right
    (m := m) (μ := μ) stronglyMeasurable_condExp hpint integrable_condExp
  exact (condExp_condExp_of_le hmn hn).symm.trans
    ((condExp_congr_ae hj).trans (hpull.trans (by
      filter_upwards [condExp_condExp_of_le (f := (U ⁻¹' s).indicator (fun _ => (1 : ℝ)))
        (μ := μ) hmn hn] with ω hω
      exact congrArg (fun z => z * (μ⟦V ⁻¹' t | m⟧) ω) hω)))

private theorem score_preserves_probabilities {Ω C S : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace C] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → C) (E : Ω → ℝ × ℝ)
    (ρ : C → S) (law : S → Measure (ℝ × ℝ)) (hX : Measurable X)
    (hE : Measurable E) (hρ : Measurable ρ)
    (hlaw : ∀ t, MeasurableSet t → Measurable (fun g => (law g).real t))
    (hcond : ∀ᵐ x ∂μ.map X, condDistrib E X μ x = law (ρ x))
    (t : Set (ℝ × ℝ)) (ht : MeasurableSet t) :
    μ⟦E ⁻¹' t | MeasurableSpace.comap X inferInstance⟧ =ᵐ[μ]
      μ⟦E ⁻¹' t | MeasurableSpace.comap (fun ω => ρ (X ω)) inferInstance⟧ := by
  let m := MeasurableSpace.comap (fun ω => ρ (X ω)) inferInstance
  have hmn : m ≤ MeasurableSpace.comap X inferInstance :=
    (hρ.comp (comap_measurable X)).comap_le
  have hm : m ≤ mΩ := (hρ.comp hX).comap_le
  have heq : μ⟦E ⁻¹' t | MeasurableSpace.comap X inferInstance⟧ =ᵐ[μ]
      fun ω => (law (ρ (X ω))).real t := by
    refine (condDistrib_ae_eq_condExp hX hE ht).symm.trans ?_
    filter_upwards [ae_of_ae_map hX.aemeasurable hcond] with ω hω
    exact congrArg (fun z => z.real t) hω
  have hf : StronglyMeasurable[m] (fun ω => (law (ρ (X ω))).real t) :=
    ((hlaw t ht).comp (comap_measurable (fun ω => ρ (X ω)))).stronglyMeasurable
  have hfi : Integrable (fun ω => (law (ρ (X ω))).real t) μ :=
    integrable_condExp.congr heq
  have heqm : μ⟦E ⁻¹' t | m⟧ =ᵐ[μ] fun ω => (law (ρ (X ω))).real t :=
    (condExp_condExp_of_le hmn hX.comap_le).symm.trans
      ((condExp_congr_ae heq).trans (by
        rw [condExp_of_stronglyMeasurable hm hf hfi]))
  exact heq.trans heqm.symm

private theorem independent_conditional_mean {Ω S : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace S] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (score : Ω → S) (U : Ω → ℝ) (E : Ω → ℝ × ℝ)
    (hscore : Measurable score) (hU : Measurable U) (hE : Measurable E)
    (hUint : Integrable U μ)
    (hind : CondIndepFun (MeasurableSpace.comap score inferInstance) hscore.comap_le U E μ) :
    μ[U | MeasurableSpace.comap (fun ω => (score ω, E ω)) inferInstance] =ᵐ[μ]
      μ[U | MeasurableSpace.comap score inferInstance] := by
  have hcond := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hU hE hscore).mp hind.symm
  have hc := ae_of_ae_map (hscore.prodMk hE).aemeasurable hcond
  refine (condExp_ae_eq_integral_condDistrib' (hscore.prodMk hE) hUint).trans ?_
  refine Filter.EventuallyEq.trans ?_ (condExp_ae_eq_integral_condDistrib' hscore hUint).symm
  filter_upwards [hc] with ω hω
  change (∫ y, y ∂condDistrib U (fun ω => (score ω, E ω)) μ (score ω, E ω)) = _
  rw [hω]
  rfl

private theorem independent_error_mean {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (error : Ω → ℝ) (J : Ω → S) (herror : Integrable error μ)
    (hJ : Measurable J) (hind : IndepFun error J μ) :
    μ[error | MeasurableSpace.comap J inferInstance] =ᵐ[μ] fun _ => ∫ ω, error ω ∂μ := by
  let e := herror.1.mk error
  have he : Measurable e := herror.1.stronglyMeasurable_mk.measurable
  have heq : error =ᵐ[μ] e := herror.1.ae_eq_mk
  have hi := (IndepFun_iff_Indep e J μ).mp (hind.congr heq Filter.EventuallyEq.rfl)
  refine (condExp_congr_ae heq).trans ?_
  refine (condExp_indep_eq he.comap_le hJ.comap_le
    (comap_measurable e).stronglyMeasurable hi).trans ?_
  exact Filter.Eventually.of_forall fun _ => integral_congr_ae heq.symm

private theorem additive_conditional_mean {Ω S : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace S] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (score : Ω → S) (E : Ω → ℝ × ℝ) (potential : (ℝ × ℝ) → Ω → ℝ)
    (Y H error : Ω → ℝ) (β₀ δ₁ δ₂ : ℝ) (hscore : Measurable score)
    (hE : Measurable E) (hH : Measurable H) (hHint : Integrable H μ)
    (herror : Integrable error μ) (hY : Integrable Y μ)
    (hmodel : ∀ᵐ ω ∂μ, ∀ a : ℝ × ℝ,
      potential a ω = β₀ + δ₁ * a.1 + δ₂ * a.2 + H ω + error ω)
    (hconsistency : ∀ᵐ ω ∂μ, Y ω = potential (E ω) ω)
    (hbalance : CondIndepFun (MeasurableSpace.comap score inferInstance)
      hscore.comap_le H E μ)
    (hind : IndepFun error (fun ω => (score ω, E ω)) μ) :
    ∃ adjustment : S → ℝ, Measurable adjustment ∧
      (∀ a, μ[potential a | MeasurableSpace.comap score inferInstance] =ᵐ[μ]
        fun ω => β₀ + δ₁ * a.1 + δ₂ * a.2 + adjustment (score ω)) ∧
      (μ[Y | MeasurableSpace.comap (fun ω => (score ω, E ω)) inferInstance] =ᵐ[μ]
        fun ω => β₀ + δ₁ * (E ω).1 + δ₂ * (E ω).2 + adjustment (score ω)) := by
  obtain ⟨adjustment, hadj, heq⟩ :=
    (stronglyMeasurable_condExp (μ := μ) (m := MeasurableSpace.comap score inferInstance)
      (f := H)).measurable.exists_eq_measurable_comp
  have hescore := independent_error_mean μ error score herror hscore
    (hind.comp measurable_id measurable_fst)
  have hejoint := independent_error_mean μ error (fun ω => (score ω, E ω))
    herror (hscore.prodMk hE) hind
  refine ⟨fun g => adjustment g + ∫ ω, error ω ∂μ, hadj.add measurable_const, ?_, ?_⟩
  · intro a
    have hp : potential a =ᵐ[μ]
        (fun _ => β₀ + δ₁ * a.1 + δ₂ * a.2) + H + error := by
      filter_upwards [hmodel] with ω hω using hω a
    have hc : Integrable (fun _ : Ω => β₀ + δ₁ * a.1 + δ₂ * a.2) μ := integrable_const _
    filter_upwards [condExp_congr_ae (m := MeasurableSpace.comap score inferInstance) hp,
      condExp_add (m := MeasurableSpace.comap score inferInstance) (hc.add hHint) herror,
      condExp_add (m := MeasurableSpace.comap score inferInstance) hc hHint, hescore]
      with ω hω h₁ h₂ h₃
    simp only [Pi.add_apply] at h₁ h₂
    rw [condExp_const hscore.comap_le] at h₂
    have hhω := congrFun heq ω
    change (μ[H | MeasurableSpace.comap score inferInstance]) ω = adjustment (score ω) at hhω
    linarith
  · let L : Ω → ℝ := fun ω => β₀ + δ₁ * (E ω).1 + δ₂ * (E ω).2
    have ho : Y =ᵐ[μ] L + H + error := by
      filter_upwards [hmodel, hconsistency] with ω hm hc using hc.trans (hm (E ω))
    have hlint : Integrable L μ := ((hY.sub hHint).sub herror).congr (by
      filter_upwards [ho] with ω hω
      change Y ω - H ω - error ω = L ω
      change Y ω = L ω + H ω + error ω at hω
      linarith)
    have hL : StronglyMeasurable[MeasurableSpace.comap
        (fun ω => (score ω, E ω)) inferInstance] L := by
      exact (measurable_const.add (measurable_const.mul
        ((comap_measurable (fun ω => (score ω, E ω))).snd.fst))).add
          (measurable_const.mul ((comap_measurable (fun ω => (score ω, E ω))).snd.snd))
        |>.stronglyMeasurable
    have hhjoint := independent_conditional_mean μ score H E hscore hH hE hHint hbalance
    filter_upwards [condExp_congr_ae (m := MeasurableSpace.comap
      (fun ω => (score ω, E ω)) inferInstance) ho,
      condExp_add (m := MeasurableSpace.comap (fun ω => (score ω, E ω)) inferInstance)
        (hlint.add hHint) herror,
      condExp_add (m := MeasurableSpace.comap (fun ω => (score ω, E ω)) inferInstance)
        hlint hHint, hhjoint, hejoint] with ω hω h₁ h₂ h₃ h₄
    simp only [Pi.add_apply] at h₁ h₂
    rw [condExp_of_stronglyMeasurable (hscore.prodMk hE).comap_le hL hlint] at h₂
    have hhω := congrFun heq ω
    change (μ[H | MeasurableSpace.comap score inferInstance]) ω = adjustment (score ω) at hhω
    change (μ[Y | MeasurableSpace.comap (fun ω => (score ω, E ω)) inferInstance]) ω =
      L ω + (adjustment (score ω) + ∫ ω, error ω ∂μ)
    linarith

/- The level set is a proper affine subspace, so its nullity is a special case of
`MeasureTheory.Measure.addHaar_affineSubspace`. -/
private theorem affine_fiber_null (b₁ b₂ c : ℝ) (hb : b₁ ≠ 0 ∨ b₂ ≠ 0) :
    volume {a : ℝ × ℝ | b₁ * a.1 + b₂ * a.2 = c} = 0 := by
  have hs : MeasurableSet {a : ℝ × ℝ | b₁ * a.1 + b₂ * a.2 = c} :=
    measurableSet_eq_fun ((measurable_const.mul measurable_fst).add
      (measurable_const.mul measurable_snd)) measurable_const
  rw [Measure.volume_eq_prod]
  rcases hb with hb₁ | hb₂
  · rw [Measure.prod_apply_symm hs]
    have hz : ∀ y : ℝ, volume ((fun x : ℝ => (x, y)) ⁻¹'
        {a : ℝ × ℝ | b₁ * a.1 + b₂ * a.2 = c}) = 0 := by
      intro y
      refine measure_mono_null ?_ (measure_singleton ((c - b₂ * y) / b₁))
      intro x hx
      change x = (c - b₂ * y) / b₁
      apply (eq_div_iff hb₁).2
      change b₁ * x + b₂ * y = c at hx
      linarith
    simp only [hz, lintegral_zero]
  · rw [Measure.prod_apply hs]
    have hz : ∀ x : ℝ, volume (Prod.mk x ⁻¹'
        {a : ℝ × ℝ | b₁ * a.1 + b₂ * a.2 = c}) = 0 := by
      intro x
      refine measure_mono_null ?_ (measure_singleton ((c - b₁ * x) / b₂))
      intro y hy
      change y = (c - b₁ * x) / b₂
      apply (eq_div_iff hb₂).2
      change b₁ * x + b₂ * y = c at hy
      linarith
    simp only [hz, lintegral_zero]

private theorem affine_coefficients_zero {Ω C : Type*} [MeasurableSpace Ω]
    [MeasurableSpace C] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → C) (E : Ω → ℝ × ℝ) (hX : Measurable X) (hE : Measurable E)
    (density : C → (ℝ × ℝ) → ℝ≥0∞)
    (hdensity : ∀ᵐ x ∂μ.map X, condDistrib E X μ x = volume.withDensity (density x))
    (b₁ b₂ : ℝ) (k : C → ℝ) (hk : Measurable k)
    (hrel : ∀ᵐ ω ∂μ, b₁ * (E ω).1 + b₂ * (E ω).2 = k (X ω)) :
    b₁ = 0 ∧ b₂ = 0 := by
  by_cases hb : b₁ = 0 ∧ b₂ = 0
  · exact hb
  have hne : b₁ ≠ 0 ∨ b₂ ≠ 0 := by
    by_cases h₁ : b₁ = 0
    · exact Or.inr (fun h₂ => hb ⟨h₁, h₂⟩)
    · exact Or.inl h₁
  have hmeas : MeasurableSet {p : C × (ℝ × ℝ) |
      b₁ * p.2.1 + b₂ * p.2.2 = k p.1} :=
    measurableSet_eq_fun ((measurable_const.mul measurable_snd.fst).add
      (measurable_const.mul measurable_snd.snd)) (hk.comp measurable_fst)
  have hjoint : ∀ᵐ p ∂μ.map (fun ω => (X ω, E ω)),
      b₁ * p.2.1 + b₂ * p.2.2 = k p.1 :=
    (ae_map_iff (hX.prodMk hE).aemeasurable hmeas).mpr hrel
  rw [← compProd_map_condDistrib hX.aemeasurable hE.aemeasurable] at hjoint
  have hcond := Measure.ae_ae_of_ae_compProd hjoint
  obtain ⟨ω, hω, hd⟩ := (ae_of_ae_map hX.aemeasurable (hcond.and hdensity)).exists
  have hzero : (condDistrib E X μ (X ω))
      {a : ℝ × ℝ | b₁ * a.1 + b₂ * a.2 = k (X ω)} = 0 := by
    rw [hd]
    exact withDensity_absolutelyContinuous _ _ (affine_fiber_null b₁ b₂ (k (X ω)) hne)
  have hnot := (measure_eq_zero_iff_ae_notMem).mp hzero
  obtain ⟨a, ha, hna⟩ := (hω.and hnot).exists
  exact False.elim (hna ha)

private theorem score_identifies_of_law {Ω F C S : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace F] [MeasurableSpace C] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → F) (X : Ω → C)
    (exposure : F → ℝ × ℝ) (potential : (ℝ × ℝ) → Ω → ℝ) (Y : Ω → ℝ)
    (hA : Measurable A) (hX : Measurable X) (hexposure : Measurable exposure)
    (hpotential : ∀ a, Measurable (potential a))
    (hunconfounded : ∀ a, CondIndepFun (MeasurableSpace.comap X inferInstance)
      hX.comap_le (potential a) A μ)
    (density : C → (ℝ × ℝ) → ℝ≥0∞)
    (hdensity : ∀ᵐ x ∂μ.map X,
      condDistrib (fun ω => exposure (A ω)) X μ x = volume.withDensity (density x))
    (β₀ δ₁ δ₂ : ℝ) (h : C → ℝ) (error : Ω → ℝ) (hh : Measurable h)
    (hhint : Integrable (fun ω => h (X ω)) μ) (herror : Integrable error μ)
    (herror_indep : IndepFun error (fun ω => (A ω, X ω)) μ)
    (hY : Integrable Y μ)
    (hmodel : ∀ᵐ ω ∂μ, ∀ a : ℝ × ℝ,
      potential a ω = β₀ + δ₁ * a.1 + δ₂ * a.2 + h (X ω) + error ω)
    (hconsistency : ∀ᵐ ω ∂μ, Y ω = potential (exposure (A ω)) ω)
    (ρ : C → S) (law : S → Measure (ℝ × ℝ)) (hρ : Measurable ρ)
    (hlaw : ∀ t, MeasurableSet t → Measurable (fun g => (law g).real t))
    (hcond : ∀ᵐ x ∂μ.map X,
      condDistrib (fun ω => exposure (A ω)) X μ x = law (ρ x)) :
    ScoreIdentifies μ (fun ω => exposure (A ω)) potential Y β₀ δ₁ δ₂
      (fun ω => ρ (X ω)) (hρ.comp hX) := by
  let E : Ω → ℝ × ℝ := fun ω => exposure (A ω)
  let score : Ω → S := fun ω => ρ (X ω)
  let m := MeasurableSpace.comap score inferInstance
  let n := MeasurableSpace.comap X inferInstance
  let : MeasurableSpace Ω := mΩ
  have hE : Measurable E := hexposure.comp hA
  have hscore : Measurable score := hρ.comp hX
  have hmn : m ≤ n := (hρ.comp (comap_measurable X)).comap_le
  have hp : ∀ t, MeasurableSet t → μ⟦E ⁻¹' t | n⟧ =ᵐ[μ] μ⟦E ⁻¹' t | m⟧ :=
    score_preserves_probabilities μ X E ρ law hX hE hρ hlaw hcond
  have hbal : ∀ a, CondIndepFun m hscore.comap_le (potential a) E μ := by
    intro a
    exact coarsen_independence μ m n hmn hX.comap_le (potential a) E
      (hpotential a) hE ((hunconfounded a).comp measurable_id hexposure) hp
  have hhbal : CondIndepFun m hscore.comap_le (fun ω => h (X ω)) E μ :=
    coarsen_independence μ m n hmn hX.comap_le (fun ω => h (X ω)) E
      (hh.comp hX) hE (condIndepFun_of_measurable_left
        (hm' := hX.comap_le) (hh.comp (comap_measurable X)) hE) hp
  have herr : IndepFun error (fun ω => (score ω, E ω)) μ :=
    herror_indep.comp measurable_id
      ((hρ.comp measurable_snd).prodMk (hexposure.comp measurable_fst))
  obtain ⟨adjustment, hadj, hfixed, hobs⟩ := additive_conditional_mean μ score E
    potential Y (fun ω => h (X ω)) error β₀ δ₁ δ₂ hscore hE (hh.comp hX)
      hhint herror hY hmodel hconsistency hhbal herr
  let mean : S × (ℝ × ℝ) → ℝ :=
    fun ga => β₀ + δ₁ * ga.2.1 + δ₂ * ga.2.2 + adjustment ga.1
  have hmean : Measurable mean :=
    ((measurable_const.add (measurable_const.mul measurable_snd.fst)).add
      (measurable_const.mul measurable_snd.snd)).add (hadj.comp measurable_fst)
  refine ⟨hbal, mean, hmean, hfixed, hobs, ⟨adjustment, hadj, fun _ _ => rfl⟩, ?_⟩
  intro b₁ b₂ other hother hfit
  have hrel : ∀ᵐ ω ∂μ,
      (b₁ - δ₁) * (E ω).1 + (b₂ - δ₂) * (E ω).2 =
        adjustment (ρ (X ω)) - other (ρ (X ω)) := by
    filter_upwards [hobs, hfit] with ω hω hoω
    change _ = β₀ + δ₁ * (E ω).1 + δ₂ * (E ω).2 + adjustment (ρ (X ω)) at hω
    change _ = β₀ + b₁ * (E ω).1 + b₂ * (E ω).2 + other (ρ (X ω)) at hoω
    linarith
  have hz := affine_coefficients_zero μ X E hX hE density hdensity (b₁ - δ₁) (b₂ - δ₂)
    (fun x => adjustment (ρ x) - other (ρ x)) ((hadj.comp hρ).sub (hother.comp hρ)) hrel
  exact ⟨sub_eq_zero.mp hz.1, sub_eq_zero.mp hz.2⟩

/-- **Generalized propensity score under spatial interference.**
For each location, potential outcomes factor through direct exposure and the
spillover integral. Under full-field unconfoundedness, positivity, consistency,
and the additive outcome model with error independent of the joint exposure
and covariate fields, the whole conditional exposure density balances each
potential outcome and identifies its conditional mean and both regression
slopes. An injectively indexed finite-dimensional density family also gives
these conclusions with its parameter vector as the score.

The entire density function is represented by its induced measure
`volume.withDensity (density s x)`, with the measurable structure on measures.
This retains the whole exposure law and identifies densities only up to
Lebesgue-null sets; it never evaluates a density at the observed exposure.
`hdensity` ties this representation to the regular conditional distribution.
Positivity is overlap with the marginal exposure law, almost everywhere in
covariates. The integral formulation allows general spatial domains and also
weighted sums by choosing counting measure.

Measurability and finite first moments make the conditional means meaningful;
`hspill` requires the defining spatial integral to exist. `ScoreIdentifies`
states a common measurable mean version at every fixed exposure pair and for
the observed joint conditioning, rather than conditioning on a null singleton.
The error need not have mean zero: its constant mean enters the adjustment.
The parameter refinement uses its conditional-law representation directly and
makes no claim about a measurable inverse of the density parametrization.

Source: A. Giffin, B. J. Reich, S. Yang et al., "Generalized propensity score
approach to causal inference with spatial interference", Biometrics (2022),
https://doi.org/10.1111/biom.13745, assumptions 1–5, equations (1)–(3),
Theorem 1 and Corollary 1. -/
public theorem generalizedPropensityScore_spatialInterference
    {Ω D F C : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MetricSpace D] [MeasurableSpace D] [MeasurableSpace F] [MeasurableSpace C]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure D)
    (kernel : ℝ → ℝ) (hkernel : Measurable kernel)
    (hkernel_bounds : ∀ d : ℝ, 0 ≤ d → 0 ≤ kernel d ∧ kernel d ≤ 1)
    (field : F → D → ℝ) (A : Ω → F) (X : Ω → C)
    (hA : Measurable A) (hX : Measurable X)
    (hexposure : ∀ s, Measurable (spatialExposure ν kernel field s))
    (hspill : ∀ s, ∀ᵐ ω ∂μ,
      IntegrableOn (fun t => kernel (dist s t) * field (A ω) t) {t | t ≠ s} ν)
    (fieldPotential : D → F → Ω → ℝ)
    (potential : D → (ℝ × ℝ) → Ω → ℝ) (Y : D → Ω → ℝ)
    (hfactor : ∀ s a ω,
      fieldPotential s a ω = potential s (spatialExposure ν kernel field s a) ω)
    (hpotential : ∀ s a, Measurable (potential s a))
    (hY : ∀ s, Integrable (Y s) μ)
    (hunconfounded : ∀ s a, CondIndepFun
      (MeasurableSpace.comap X inferInstance) hX.comap_le (potential s a) A μ)
    (density : D → C → (ℝ × ℝ) → ℝ≥0∞)
    (hmeas_density : ∀ s, Measurable (density s).uncurry)
    (hdensity : ∀ s, ∀ᵐ x ∂μ.map X,
      condDistrib (fun ω => spatialExposure ν kernel field s (A ω)) X μ x =
        volume.withDensity (density s x))
    (hpositive : ∀ s, ∀ᵐ x ∂μ.map X,
      ∀ᵐ a ∂μ.map (fun ω => spatialExposure ν kernel field s (A ω)),
        0 < density s x a)
    (hconsistency : ∀ s, ∀ᵐ ω ∂μ,
      Y s ω = potential s (spatialExposure ν kernel field s (A ω)) ω)
    (β₀ δ₁ δ₂ : ℝ) (h : C → D → ℝ) (error : D → Ω → ℝ)
    (hh : ∀ s, Measurable (fun x => h x s))
    (hh_integrable : ∀ s, Integrable (fun ω => h (X ω) s) μ)
    (herror : ∀ s, Integrable (error s) μ)
    (herror_indep : ∀ s, IndepFun (error s) (fun ω => (A ω, X ω)) μ)
    (hmodel : ∀ s, ∀ᵐ ω ∂μ, ∀ a : ℝ × ℝ,
      potential s a ω = β₀ + δ₁ * a.1 + δ₂ * a.2 + h (X ω) s + error s ω) :
    (∀ s, ScoreIdentifies μ
      (fun ω => spatialExposure ν kernel field s (A ω)) (potential s) (Y s)
      β₀ δ₁ δ₂ (fun ω => volume.withDensity (density s (X ω)))
      ((measurable_withDensity (hmeas_density s)).comp hX)) ∧
    (∀ (r : ℕ) (parameter : D → C → Fin r → ℝ)
      (family : (Fin r → ℝ) → (ℝ × ℝ) → ℝ≥0∞),
      (∀ s, Measurable (parameter s)) → Measurable family.uncurry →
      (∀ θ, ∫⁻ a, family θ a ∂volume = 1) → Function.Injective family →
      (∀ s, ∀ᵐ x ∂μ.map X,
        condDistrib (fun ω => spatialExposure ν kernel field s (A ω)) X μ x =
          volume.withDensity (family (parameter s x))) →
      ∀ s (hparameter : Measurable (parameter s)), ScoreIdentifies μ
        (fun ω => spatialExposure ν kernel field s (A ω)) (potential s) (Y s)
        β₀ δ₁ δ₂ (fun ω => parameter s (X ω)) (hparameter.comp hX)) := by
  have _ := hkernel
  have _ := hkernel_bounds
  have _ := hspill
  have _ := hfactor
  have _ := hpositive
  constructor
  · intro s
    exact score_identifies_of_law μ A X (spatialExposure ν kernel field s)
      (potential s) (Y s) hA hX (hexposure s) (hpotential s) (hunconfounded s)
      (density s) (hdensity s) β₀ δ₁ δ₂ (fun x => h x s) (error s) (hh s)
      (hh_integrable s) (herror s) (herror_indep s) (hY s) (hmodel s)
      (hconsistency s) (fun x => volume.withDensity (density s x)) id
      (measurable_withDensity (hmeas_density s))
      (fun t ht => (Measure.measurable_coe ht).ennreal_toReal) (hdensity s)
  · intro r parameter family hparameter hfamily hmass hinjective hfamily_law s hs
    exact score_identifies_of_law μ A X (spatialExposure ν kernel field s)
      (potential s) (Y s) hA hX (hexposure s) (hpotential s) (hunconfounded s)
      (density s) (hdensity s) β₀ δ₁ δ₂ (fun x => h x s) (error s) (hh s)
      (hh_integrable s) (herror s) (herror_indep s) (hY s) (hmodel s)
      (hconsistency s) (parameter s) (fun θ => volume.withDensity (family θ)) hs
      (fun t ht => ((Measure.measurable_coe ht).comp
        (measurable_withDensity hfamily)).ennreal_toReal) (hfamily_law s)

end WantedExt.Biology.GeneralizedPropensityScoreSpatialInterferenceWanted
