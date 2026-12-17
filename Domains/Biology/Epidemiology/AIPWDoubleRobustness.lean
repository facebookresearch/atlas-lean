/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Causality.AugmentedIPW.MissingOutcomes
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Double robustness of augmented inverse probability weighting

`WantedExt.Biology.AIPWDoubleRobustnessWanted.empiricalAIPW` and
`WantedExt.Biology.AIPWDoubleRobustnessWanted.empiricalAIPWATE` average the canonical scores.

The private lemmas
`WantedExt.Biology.AIPWDoubleRobustnessWanted.event_mean`,
`WantedExt.Biology.AIPWDoubleRobustnessWanted.population`,
`WantedExt.Biology.AIPWDoubleRobustnessWanted.control_propensity`, and
`WantedExt.Biology.AIPWDoubleRobustnessWanted.ate_population` establish the conditional mean
factorization and population identities. The private lemma
`WantedExt.Biology.AIPWDoubleRobustnessWanted.consistency` combines parameter convergence,
continuity at the limit, and a uniform law of large numbers.

## Main results

* `WantedExt.Biology.AIPWDoubleRobustnessWanted.doubleRobustness` proves the missing-outcome
  population bias identity, population ATE double robustness, and fitted-estimator consistency
  under the stated convergence, continuity, and uniform law of large numbers assumptions.

Source: H. Bang and J. M. Robins, *Doubly robust estimation in missing data and causal
inference models*, Biometrics 61 (2005), 962–973,
https://doi.org/10.1111/j.1541-0420.2005.00377.x.
-/

@[expose] public section

namespace WantedExt.Biology.AIPWDoubleRobustnessWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open MathlibExt.Probability.Causality
open MissingOutcomes

/-- Average of the canonical missing-outcome score over the first `n` observations. -/
noncomputable def empiricalAIPW {Ω S : Type*} (R : Set Ω) (Y π m : Ω → ℝ)
    (W : ℕ → S → Ω) (n : ℕ) (s : S) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, aipwScore R id π m Y (W i s)

/-- Average of the canonical ATE score of the observed outcome over the first `n` observations. -/
noncomputable def empiricalAIPWATE {Ω S : Type*} (R : Set Ω) (Y₀ Y e m₀ m₁ : Ω → ℝ)
    (W : ℕ → S → Ω) (n : ℕ) (s : S) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
    aipwATEScore R id e m₀ m₁ (observed R Y₀ Y) (W i s)

private lemma event_mean {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : MeasurableSpace Ω) (hG : G ≤ mΩ)
    (R : Set Ω) (hR : MeasurableSet[mΩ] R) (Y : Ω → ℝ) (hY : Measurable[mΩ] Y)
    (hYi : Integrable Y μ)
    (hp_nonneg : ∀ᵐ ω ∂μ, 0 ≤ μ[R.indicator (1 : Ω → ℝ) | G] ω)
    (hMAR : ∀ B : Set ℝ, MeasurableSet B →
      μ[(R ∩ Y ⁻¹' B).indicator (1 : Ω → ℝ) | G] =ᵐ[μ]
        μ[R.indicator (1 : Ω → ℝ) | G] * μ[(Y ⁻¹' B).indicator (1 : Ω → ℝ) | G]) :
    μ[R.indicator Y | G] =ᵐ[μ]
      μ[R.indicator (1 : Ω → ℝ) | G] * μ[Y | G] := by
  let : MeasurableSpace Ω := mΩ
  let p := μ[R.indicator (1 : Ω → ℝ) | G]
  have hp : StronglyMeasurable[G] p := stronglyMeasurable_condExp
  have hp0 : ∀ᵐ ω ∂μ, 0 ≤ p ω := hp_nonneg
  have hp1 : ∀ᵐ ω ∂μ, p ω ≤ 1 :=
    condExp_le_nonneg_const zero_le_one (.of_forall (by intro ω; by_cases h : ω ∈ R <;> simp [h]))
  have hpb : ∀ᵐ ω ∂μ, ‖p ω‖ ≤ 1 := by
    filter_upwards [hp0, hp1] with ω h0 h1
    simpa [Real.norm_eq_abs, abs_of_nonneg h0] using h1
  have hpY : Integrable (p * Y) μ := hYi.bdd_mul (hp.mono hG).aestronglyMeasurable hpb
  have hset : ∀ s : Set Ω, MeasurableSet[G] s →
      ∫ ω in s, R.indicator Y ω ∂μ = ∫ ω in s, p ω * Y ω ∂μ := by
    intro s hs
    let ν₁ := (μ.restrict s).restrict R
    let ν₂ := (μ.restrict s).withDensity (fun ω => ENNReal.ofReal (p ω))
    have : IsFiniteMeasure ν₂ := isFiniteMeasure_withDensity_ofReal integrable_condExp.restrict.2
    have hmass : ∀ B : Set ℝ, MeasurableSet B →
        ν₁.real (Y ⁻¹' B) = ν₂.real (Y ⁻¹' B) := by
      intro B hB
      let A := Y ⁻¹' B
      have hA : MeasurableSet[mΩ] A := hY hB
      have hAi : Integrable (A.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hA
      have hpA : Integrable (p * A.indicator (1 : Ω → ℝ)) μ :=
        hAi.bdd_mul (hp.mono hG).aestronglyMeasurable hpb
      have hpull := condExp_mul_of_stronglyMeasurable_left hp hpA hAi
      have hmass₁ : ν₁.real A = ∫ ω in s, (R ∩ A).indicator (1 : Ω → ℝ) ω ∂μ := by
        change ν₁.real A = ∫ ω in s, (R ∩ A).indicator (fun _ => (1 : ℝ)) ω ∂μ
        simp only [ν₁, Measure.real, Measure.restrict_apply hA,
          Measure.restrict_apply (hA.inter hR), setIntegral_indicator (hR.inter hA),
          setIntegral_const, smul_eq_mul, mul_one]
        have he : (A ∩ R) ∩ s = s ∩ (R ∩ A) := by
          ext ω
          simp only [Set.mem_inter_iff]
          tauto
        rw [he]
      have hmass₂ : ν₂.real A = ∫ ω in s, p ω * A.indicator (1 : Ω → ℝ) ω ∂μ := by
        rw [withDensity_real_apply_eq_integral ((hp.mono hG).measurable.ennreal_ofReal.aemeasurable)
          (.of_forall (by intro ω _; exact ENNReal.ofReal_lt_top)) hA.nullMeasurableSet]
        rw [Measure.restrict_restrict hA, Set.inter_comm A s, ← setIntegral_indicator hA]
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hp0] with ω h0
        by_cases hω : ω ∈ A <;> simp [hω, ENNReal.toReal_ofReal h0]
      rw [hmass₁, hmass₂]
      rw [← setIntegral_condExp hG (f := (R ∩ A).indicator (1 : Ω → ℝ))
        ((integrable_const (1 : ℝ)).indicator (hR.inter hA)) hs]
      calc
        _ = ∫ ω in s, p ω * μ[A.indicator (1 : Ω → ℝ) | G] ω ∂μ :=
          integral_congr_ae (ae_restrict_of_ae (hMAR B hB))
        _ = ∫ ω in s, μ[p * A.indicator (1 : Ω → ℝ) | G] ω ∂μ :=
          integral_congr_ae (ae_restrict_of_ae hpull.symm)
        _ = _ := setIntegral_condExp hG hpA hs
    have heq : Measure.map Y ν₁ = Measure.map Y ν₂ := by
      apply Measure.ext
      intro B hB
      rw [Measure.map_apply hY hB, Measure.map_apply hY hB]
      apply le_antisymm
      · exact (ENNReal.toReal_le_toReal (measure_ne_top ν₁ _) (measure_ne_top ν₂ _)).mp
          (hmass B hB).le
      · exact (ENNReal.toReal_le_toReal (measure_ne_top ν₂ _) (measure_ne_top ν₁ _)).mp
          (hmass B hB).ge
    have hi : ∫ ω, Y ω ∂ν₁ = ∫ ω, Y ω ∂ν₂ := by
      change ∫ ω, id (Y ω) ∂ν₁ = ∫ ω, id (Y ω) ∂ν₂
      rw [← integral_map hY.aemeasurable measurable_id.aestronglyMeasurable,
        ← integral_map hY.aemeasurable measurable_id.aestronglyMeasurable, heq]
    rw [setIntegral_indicator hR]
    change ∫ ω, Y ω ∂μ.restrict (s ∩ R) = _
    have he : (μ.restrict s).restrict R = μ.restrict (s ∩ R) := by
      rw [Measure.restrict_restrict hR, Set.inter_comm]
    rw [← he]
    change ∫ ω, Y ω ∂ν₁ = _
    rw [hi, integral_withDensity_eq_integral_toReal_smul
      (hp.mono hG).measurable.ennreal_ofReal
      (.of_forall (by intro ω; exact ENNReal.ofReal_lt_top))]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hp0] with ω h0
    simp [ENNReal.toReal_ofReal h0]
  have hcond : μ[R.indicator Y | G] =ᵐ[μ] μ[p * Y | G] := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hG (hYi.indicator hR)
      (fun _ _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable).symm
    exact (setIntegral_condExp hG hpY hs).trans (hset s hs).symm
  exact hcond.trans (condExp_mul_of_stronglyMeasurable_left hp hpY hYi)

private lemma population {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : MeasurableSpace Ω) (hG : G ≤ mΩ)
    (R : Set Ω) (hR : MeasurableSet[mΩ] R) (Y : Ω → ℝ) (hYi : Integrable Y μ)
    (hmean : μ[R.indicator Y | G] =ᵐ[μ]
      μ[R.indicator (1 : Ω → ℝ) | G] * μ[Y | G]) :
    (∀ (π m : Ω → ℝ) (_hπ : StronglyMeasurable[G] π)
        (_hm : StronglyMeasurable[G] m) (_hm₂ : MemLp m 2 μ)
        (ε : ℝ) (_hε : 0 < ε) (_hπLower : ∀ᵐ ω ∂μ, ε ≤ π ω),
      Integrable (aipwScore R id π m Y) μ ∧
      Integrable (fun ω => R.indicator Y ω / π ω -
        (R.indicator (1 : Ω → ℝ) ω - π ω) * m ω / π ω) μ ∧
      Integrable (fun ω => (μ[R.indicator (1 : Ω → ℝ) | G] ω - π ω) *
        (μ[Y | G] ω - m ω) / π ω) μ ∧
      (∀ᵐ ω ∂μ, aipwScore R id π m Y ω = R.indicator Y ω / π ω -
        (R.indicator (1 : Ω → ℝ) ω - π ω) * m ω / π ω) ∧
      (∫ ω, aipwScore R id π m Y ω ∂μ) - (∫ ω, Y ω ∂μ) =
        ∫ ω, (μ[R.indicator (1 : Ω → ℝ) | G] ω - π ω) *
          (μ[Y | G] ω - m ω) / π ω ∂μ ∧
      ((π =ᵐ[μ] μ[R.indicator (1 : Ω → ℝ) | G] ∨ m =ᵐ[μ] μ[Y | G]) →
        (∫ ω, aipwScore R id π m Y ω ∂μ) = ∫ ω, Y ω ∂μ)) := by
  let : MeasurableSpace Ω := mΩ
  intro π m hπ hm hm₂ ε hε hLower
  let p := μ[R.indicator (1 : Ω → ℝ) | G]
  let c := μ[Y | G]
  let b := fun ω => (π ω)⁻¹
  have hp : StronglyMeasurable[G] p := stronglyMeasurable_condExp
  have hb : StronglyMeasurable[G] b := hπ.measurable.inv.stronglyMeasurable
  have hmi : Integrable m μ := hm₂.integrable (by norm_num)
  have hbnd : ∀ᵐ ω ∂μ, ‖b ω‖ ≤ ε⁻¹ := by
    filter_upwards [hLower] with ω hω
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos (hε.trans_le hω)]
    exact inv_anti₀ hε hω
  have hp0 : ∀ᵐ ω ∂μ, 0 ≤ p ω :=
    condExp_nonneg (.of_forall (by intro ω; simp [Set.indicator_nonneg]))
  have hp1 : ∀ᵐ ω ∂μ, p ω ≤ 1 :=
    condExp_le_nonneg_const zero_le_one (.of_forall (by intro ω; by_cases h : ω ∈ R <;> simp [h]))
  have hpb : ∀ᵐ ω ∂μ, ‖p ω‖ ≤ 1 := by
    filter_upwards [hp0, hp1] with ω h0 h1
    simpa [Real.norm_eq_abs, abs_of_nonneg h0] using h1
  have hres : Integrable (R.indicator (Y - m)) μ := (hYi.sub hmi).indicator hR
  have hweighted : Integrable (b * R.indicator (Y - m)) μ :=
    hres.bdd_mul (hb.mono hG).aestronglyMeasurable hbnd
  have hrepr : aipwScore R id π m Y = m + b * R.indicator (Y - m) := by
    ext ω
    by_cases hω : ω ∈ R <;> simp [aipwScore, b, hω, div_eq_inv_mul]
  have hscore : Integrable (aipwScore R id π m Y) μ := by
    rw [hrepr]
    exact hmi.add hweighted
  have hexp : ∀ᵐ ω ∂μ, aipwScore R id π m Y ω = R.indicator Y ω / π ω -
      (R.indicator (1 : Ω → ℝ) ω - π ω) * m ω / π ω := by
    filter_upwards [hLower] with ω hω
    have hn : π ω ≠ 0 := (hε.trans_le hω).ne'
    by_cases hr : ω ∈ R
    · simp [aipwScore, hr]
      field_simp
      ring
    · simp [aipwScore, hr]
      field_simp
  have hd : Integrable (c - m) μ := integrable_condExp.sub hmi
  have hbd : Integrable (b * (c - m)) μ :=
    hd.bdd_mul (hb.mono hG).aestronglyMeasurable hbnd
  have hterm : Integrable (p * (b * (c - m))) μ :=
    hbd.bdd_mul (hp.mono hG).aestronglyMeasurable hpb
  have hbi : Integrable (fun ω => (p ω - π ω) * (c ω - m ω) / π ω) μ := by
    refine (hterm.sub hd).congr ?_
    filter_upwards [hLower] with ω hω
    have hn : π ω ≠ 0 := (hε.trans_le hω).ne'
    dsimp [b]
    field_simp
  have hRm : R.indicator m = R.indicator (1 : Ω → ℝ) * m := by
    ext ω
    by_cases hr : ω ∈ R <;> simp [hr]
  have hRmcond : μ[R.indicator m | G] =ᵐ[μ] p * m := by
    rw [hRm]
    exact condExp_mul_of_stronglyMeasurable_right hm
      (by rw [← hRm]; exact hmi.indicator hR) ((integrable_const (1 : ℝ)).indicator hR)
  have hrescond : μ[R.indicator (Y - m) | G] =ᵐ[μ] p * (c - m) := by
    change μ[R.indicator (fun ω => Y ω - m ω) | G] =ᵐ[μ] p * (c - m)
    rw [Set.indicator_sub]
    filter_upwards [condExp_sub (hYi.indicator hR) (hmi.indicator hR) G, hmean, hRmcond]
      with ω h1 h2 h3
    simp only [Pi.sub_apply, Pi.mul_apply] at *
    change μ[R.indicator Y - R.indicator m | G] ω = p ω * (c ω - m ω)
    rw [h1, h2, h3]
    ring
  have hwcond : μ[b * R.indicator (Y - m) | G] =ᵐ[μ] p * (b * (c - m)) := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hb hweighted hres, hrescond]
      with ω h1 h2
    simp only [Pi.mul_apply, Pi.sub_apply] at *
    rw [h1, h2]
    ring
  have hwint : ∫ ω, (b * R.indicator (Y - m)) ω ∂μ = ∫ ω, (p * (b * (c - m))) ω ∂μ :=
    (integral_condExp hG).symm.trans (integral_congr_ae hwcond)
  have hbias : (∫ ω, aipwScore R id π m Y ω ∂μ) - (∫ ω, Y ω ∂μ) =
      ∫ ω, (p ω - π ω) * (c ω - m ω) / π ω ∂μ := by
    have hbeq : (fun ω => (p ω - π ω) * (c ω - m ω) / π ω) =ᵐ[μ]
        p * (b * (c - m)) - (c - m) := by
      filter_upwards [hLower] with ω hω
      have hn : π ω ≠ 0 := (hε.trans_le hω).ne'
      dsimp [b]
      field_simp
    rw [integral_congr_ae hbeq, hrepr]
    simp only [Pi.sub_apply, Pi.add_apply]
    have hi₁ := integral_sub hterm hd
    have hi₂ := integral_sub (f := c) (g := m) integrable_condExp hmi
    simp only [Pi.sub_apply] at hi₁ hi₂
    rw [hi₁, hi₂, integral_condExp hG, integral_add hmi hweighted, hwint]
    ring
  refine ⟨hscore, hscore.congr hexp, hbi, hexp, hbias, ?_⟩
  intro hcorrect
  have hz : (fun ω => (p ω - π ω) * (c ω - m ω) / π ω) =ᵐ[μ] 0 := by
    rcases hcorrect with hπc | hmc
    · filter_upwards [hπc] with ω hω
      simp [p, ← hω]
    · filter_upwards [hmc] with ω hω
      simp [c, ← hω]
  have hzero : (∫ ω, aipwScore R id π m Y ω ∂μ) - (∫ ω, Y ω ∂μ) = 0 := by
    rw [hbias, integral_congr_ae hz]
    exact integral_zero _ _
  exact sub_eq_zero.mp hzero

private lemma control_propensity {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : MeasurableSpace Ω) (hG : G ≤ mΩ)
    (R : Set Ω) (hR : MeasurableSet[mΩ] R) :
    μ[Rᶜ.indicator (1 : Ω → ℝ) | G] =ᵐ[μ]
      fun ω => 1 - μ[R.indicator (1 : Ω → ℝ) | G] ω := by
  let : MeasurableSpace Ω := mΩ
  have h : Rᶜ.indicator (1 : Ω → ℝ) = (1 : Ω → ℝ) - R.indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases hr : ω ∈ R <;> simp [hr]
  rw [h]
  have hone : (1 : Ω → ℝ) = fun _ => (1 : ℝ) := by ext; simp
  rw [hone]
  filter_upwards [condExp_sub (integrable_const (1 : ℝ))
    ((integrable_const (1 : ℝ)).indicator hR) G] with ω hω
  simpa only [Pi.sub_apply, condExp_const hG] using hω

private lemma ate_population {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : MeasurableSpace Ω) (hG : G ≤ mΩ)
    (R : Set Ω) (hR : MeasurableSet[mΩ] R) (Y : Ω → ℝ) (hYi : Integrable Y μ)
    (hmean : μ[R.indicator Y | G] =ᵐ[μ]
      μ[R.indicator (1 : Ω → ℝ) | G] * μ[Y | G])
    (Y₀ : Ω → ℝ) (hY₀ : Measurable[mΩ] Y₀) (hY₀₂ : MemLp Y₀ 2 μ)
    (hMAR₀ : ∀ B : Set ℝ, MeasurableSet B →
      μ[(Rᶜ ∩ Y₀ ⁻¹' B).indicator (1 : Ω → ℝ) | G] =ᵐ[μ]
        μ[Rᶜ.indicator (1 : Ω → ℝ) | G] * μ[(Y₀ ⁻¹' B).indicator (1 : Ω → ℝ) | G])
    (e m₀ m₁ : Ω → ℝ) (he : StronglyMeasurable[G] e)
    (hm₀ : StronglyMeasurable[G] m₀) (hm₁ : StronglyMeasurable[G] m₁)
    (hm₀₂ : MemLp m₀ 2 μ) (hm₁₂ : MemLp m₁ 2 μ)
    (ε : ℝ) (hε : 0 < ε)
    (heBounds : ∀ᵐ ω ∂μ, ε ≤ e ω ∧ ε ≤ 1 - e ω) :
    Integrable (aipwATEScore R id e m₀ m₁ (MathlibExt.Probability.Causality.observed R Y₀ Y)) μ ∧
    ((e =ᵐ[μ] μ[R.indicator (1 : Ω → ℝ) | G] ∨
      (m₀ =ᵐ[μ] μ[Y₀ | G] ∧ m₁ =ᵐ[μ] μ[Y | G])) →
      (∫ ω, aipwATEScore R id e m₀ m₁ (MathlibExt.Probability.Causality.observed R Y₀ Y) ω ∂μ) =
        ∫ ω, (Y ω - Y₀ ω) ∂μ) := by
  let : MeasurableSpace Ω := mΩ
  have hY₀i : Integrable Y₀ μ := hY₀₂.integrable (by norm_num)
  have hmean₀ := event_mean μ G hG Rᶜ hR.compl Y₀ hY₀ hY₀i
    (condExp_nonneg (.of_forall (by intro ω; simp [Set.indicator_nonneg]))) hMAR₀
  have ht := population μ G hG R hR Y hYi hmean e m₁ he hm₁ hm₁₂ ε hε
    (heBounds.mono fun _ h => h.1)
  have hc := population μ G hG Rᶜ hR.compl Y₀ hY₀i hmean₀ (fun ω => 1 - e ω) m₀
    (stronglyMeasurable_const.sub he) hm₀ hm₀₂ ε hε (heBounds.mono fun _ h => h.2)
  have htcongr := aipwScore_congr (R := R) (X := id) (π := e) (m := m₁)
    (Y := MathlibExt.Probability.Causality.observed R Y₀ Y) (Y' := Y)
    (by intro ω hω; simp [MathlibExt.Probability.Causality.observed, hω])
  have hccongr := aipwScore_congr (R := Rᶜ) (X := id) (π := fun ω => 1 - e ω) (m := m₀)
    (Y := MathlibExt.Probability.Causality.observed R Y₀ Y) (Y' := Y₀)
    (by intro ω hω; have hn : ω ∉ R := hω; simp [MathlibExt.Probability.Causality.observed, hn])
  have hrepr : aipwATEScore R id e m₀ m₁ (MathlibExt.Probability.Causality.observed R Y₀ Y) =
      aipwScore R id e m₁ Y - aipwScore Rᶜ id (fun ω => 1 - e ω) m₀ Y₀ := by
    change (fun ω => aipwScore R id e m₁ (MathlibExt.Probability.Causality.observed R Y₀ Y) ω -
      aipwScore Rᶜ id (fun ω => 1 - e ω) m₀
        (MathlibExt.Probability.Causality.observed R Y₀ Y) ω) = _
    rw [htcongr, hccongr]
    rfl
  refine ⟨by rw [hrepr]; exact ht.1.sub hc.1, ?_⟩
  intro hcorrect
  have hcorrect₁ : e =ᵐ[μ] μ[R.indicator (1 : Ω → ℝ) | G] ∨ m₁ =ᵐ[μ] μ[Y | G] :=
    hcorrect.imp id And.right
  have hcorrect₀ : (fun ω => 1 - e ω) =ᵐ[μ] μ[Rᶜ.indicator (1 : Ω → ℝ) | G] ∨
      m₀ =ᵐ[μ] μ[Y₀ | G] := by
    rcases hcorrect with hp | hm
    · left
      filter_upwards [hp, control_propensity μ G hG R hR] with ω h1 h2
      rw [h2, h1]
    · exact Or.inr hm.1
  have hi₁ := ht.2.2.2.2.2 hcorrect₁
  have hi₀ := hc.2.2.2.2.2 hcorrect₀
  rw [hrepr]
  change ∫ ω, aipwScore R id e m₁ Y ω - aipwScore Rᶜ id (fun ω => 1 - e ω) m₀ Y₀ ω ∂μ = _
  rw [integral_sub ht.1 hc.1, hi₁, hi₀, integral_sub hYi hY₀i]

private lemma consistency {S Θ : Type*} [MeasurableSpace S] [PseudoMetricSpace Θ]
    (ν : Measure S) (A : Θ → ℕ → S → ℝ) (F : Θ → ℝ)
    (θhat : ℕ → S → Θ) (θstar : Θ)
    (hFitLimit : TendstoInMeasure ν θhat atTop (fun _ => θstar))
    (hContinuous : ContinuousAt F θstar)
    (hULLN : ∀ η : ℝ, 0 < η →
      Tendsto (fun n => ν {s | ∃ θ, η ≤ |A θ n s - F θ|}) atTop (𝓝 0)) :
    TendstoInMeasure ν (fun n s => A (θhat n s) n s) atTop (fun _ => F θstar) := by
  rw [tendstoInMeasure_iff_dist] at hFitLimit ⊢
  intro η hη
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hContinuous (η / 2) (half_pos hη)
  have h1 := hULLN (η / 2) (half_pos hη)
  have h2 := hFitLimit δ hδ
  have hsum : Tendsto (fun n => ν {s | ∃ θ, η / 2 ≤ |A θ n s - F θ|} +
      ν {s | δ ≤ dist (θhat n s) θstar}) atTop (𝓝 0) := by simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) (fun n => ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro s hs
  by_cases hbad : δ ≤ dist (θhat n s) θstar
  · exact Or.inr hbad
  · left
    refine ⟨θhat n s, ?_⟩
    have hsmall : |F (θhat n s) - F θstar| < η / 2 := by
      simpa only [Real.dist_eq] using hclose (lt_of_not_ge hbad)
    have hlarge : η ≤ |A (θhat n s) n s - F θstar| := by
      simpa only [Set.mem_ofPred_eq, Real.dist_eq] using hs
    have htri := abs_sub_le (A (θhat n s) n s) (F (θhat n s)) (F θstar)
    linarith

-- Unused hypotheses below belong to the pinned statement; the proof establishes each
-- clause without referencing them by name.
set_option linter.unusedVariables false in
/-- The AIPW population bias is the expectation of the product of the two nuisance errors,
and vanishes if either nuisance is correct. The score and the bias integrand are integrable
under the stated square-integrability and lower bounds on true and working propensities.

`G` is the covariate σ-algebra; for a measurable covariate `X`, take
`G = MeasurableSpace.comap X inferInstance`. The event-factorization hypothesis `hMAR`
expresses `R ⟂ Y | G` without imposing a standard Borel assumption on the sample space.
The true nuisances are the conditional expectations `μ[R.indicator 1 | G]` and `μ[Y | G]`.
Working nuisances on `Ω` represent their compositions with `X`.

The second clause gives consistency for fitted parametric models, including fitting on the
same sample: fitted parameters converge in probability to a limit with one correct nuisance,
fitted propensities have a uniform positive lower bound, and the working scores satisfy a
uniform law of large numbers. Continuity of the population score at the limiting parameter
is the explicit population-continuity regularity condition for parametric M-estimation.
The parameter space may be any metric model space, in particular a finite-dimensional one.
The third and fourth clauses state population double robustness and empirical consistency
for the average causal effect directly, under conditional exchangeability for each potential
outcome and overlap in both arms. Empirical ATE consistency assumes convergence of the fitted
models to a limit with either the correct propensity or both correct arm regressions,
uniform fitted bounds in both arms, population ATE-score continuity, and an ATE-score
uniform law of large numbers. Measurability and square-integrability of model regressions
make the population expectations and convergence-in-probability statements well-defined.

These are population identities and asymptotic consistency claims; they do not assert
finite-sample unbiasedness with fitted nuisances.

Source: H. Bang and J. M. Robins, *Doubly robust estimation in missing data and causal
inference models*, Biometrics 61 (2005), 962–973,
https://doi.org/10.1111/j.1541-0420.2005.00377.x. -/
public theorem doubleRobustness {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : MeasurableSpace Ω) (hG : G ≤ mΩ)
    (R : Set Ω) (hR : MeasurableSet[mΩ] R) (Y : Ω → ℝ) (hY : Measurable[mΩ] Y)
    (hY₂ : MemLp Y 2 μ)
    (hMAR : ∀ B : Set ℝ, MeasurableSet B →
      μ[(R ∩ Y ⁻¹' B).indicator (1 : Ω → ℝ) | G] =ᵐ[μ]
        μ[R.indicator (1 : Ω → ℝ) | G] * μ[(Y ⁻¹' B).indicator (1 : Ω → ℝ) | G])
    (δ : ℝ) (hδ : 0 < δ)
    (hOverlap : ∀ᵐ ω ∂μ, δ ≤ μ[R.indicator (1 : Ω → ℝ) | G] ω) :
    (∀ (π m : Ω → ℝ) (hπ : StronglyMeasurable[G] π)
        (hm : StronglyMeasurable[G] m) (hm₂ : MemLp m 2 μ)
        (ε : ℝ) (hε : 0 < ε) (hπLower : ∀ᵐ ω ∂μ, ε ≤ π ω),
      Integrable (aipwScore R id π m Y) μ ∧
      Integrable (fun ω => R.indicator Y ω / π ω -
        (R.indicator (1 : Ω → ℝ) ω - π ω) * m ω / π ω) μ ∧
      Integrable (fun ω => (μ[R.indicator (1 : Ω → ℝ) | G] ω - π ω) *
        (μ[Y | G] ω - m ω) / π ω) μ ∧
      (∀ᵐ ω ∂μ, aipwScore R id π m Y ω = R.indicator Y ω / π ω -
        (R.indicator (1 : Ω → ℝ) ω - π ω) * m ω / π ω) ∧
      (∫ ω, aipwScore R id π m Y ω ∂μ) - (∫ ω, Y ω ∂μ) =
        ∫ ω, (μ[R.indicator (1 : Ω → ℝ) | G] ω - π ω) *
          (μ[Y | G] ω - m ω) / π ω ∂μ ∧
      ((π =ᵐ[μ] μ[R.indicator (1 : Ω → ℝ) | G] ∨ m =ᵐ[μ] μ[Y | G]) →
        (∫ ω, aipwScore R id π m Y ω ∂μ) = ∫ ω, Y ω ∂μ)) ∧
    (∀ {S Θ : Type*} [MeasurableSpace S] [PseudoMetricSpace Θ]
        [MeasurableSpace Θ] [BorelSpace Θ] (ν : Measure S) [IsProbabilityMeasure ν]
        (W : ℕ → S → Ω) (hW : iIndepFun (m := fun _ => mΩ) W ν)
        (hLaw : ∀ i, @IdentDistrib S Ω Ω inferInstance mΩ mΩ (W i) id ν μ)
        (π m : Θ → Ω → ℝ)
        (hModels : ∀ θ, StronglyMeasurable[G] (π θ) ∧
          StronglyMeasurable[G] (m θ) ∧ MemLp (m θ) 2 μ ∧
          ∃ ε > 0, ∀ᵐ ω ∂μ, ε ≤ π θ ω)
        (θhat : ℕ → S → Θ) (θstar : Θ)
        (hFit : ∀ n, AEMeasurable (θhat n) ν)
        (hFitLimit : TendstoInMeasure ν θhat atTop (fun _ => θstar))
        (hCorrectLimit : π θstar =ᵐ[μ] μ[R.indicator (1 : Ω → ℝ) | G] ∨
          m θstar =ᵐ[μ] μ[Y | G])
        (ε : ℝ) (hε : 0 < ε)
        (hFittedLower : ∀ n, ∀ᵐ s ∂ν, ∀ᵐ ω ∂μ, ε ≤ π (θhat n s) ω)
        (hPopulationContinuous : ContinuousAt
          (fun θ => ∫ ω, aipwScore R id (π θ) (m θ) Y ω ∂μ) θstar)
        (hULLN : ∀ η : ℝ, 0 < η →
          Tendsto (fun n => ν {s | ∃ θ, η ≤
            |empiricalAIPW R Y (π θ) (m θ) W n s -
              ∫ ω, aipwScore R id (π θ) (m θ) Y ω ∂μ|}) atTop (𝓝 0))
        (hEstimator : ∀ n, AEMeasurable
          (fun s => empiricalAIPW R Y (π (θhat n s)) (m (θhat n s)) W n s) ν),
      TendstoInMeasure ν
        (fun n s => empiricalAIPW R Y (π (θhat n s)) (m (θhat n s)) W n s)
        atTop (fun _ => ∫ ω, Y ω ∂μ)) ∧
    (∀ (Y₀ : Ω → ℝ) (hY₀ : Measurable[mΩ] Y₀) (hY₀₂ : MemLp Y₀ 2 μ)
        (hMAR₀ : ∀ B : Set ℝ, MeasurableSet B →
          μ[(Rᶜ ∩ Y₀ ⁻¹' B).indicator (1 : Ω → ℝ) | G] =ᵐ[μ]
            μ[Rᶜ.indicator (1 : Ω → ℝ) | G] *
              μ[(Y₀ ⁻¹' B).indicator (1 : Ω → ℝ) | G])
        (hControlOverlap : ∀ᵐ ω ∂μ,
          δ ≤ 1 - μ[R.indicator (1 : Ω → ℝ) | G] ω)
        (e m₀ m₁ : Ω → ℝ) (he : StronglyMeasurable[G] e)
        (hm₀ : StronglyMeasurable[G] m₀) (hm₁ : StronglyMeasurable[G] m₁)
        (hm₀₂ : MemLp m₀ 2 μ) (hm₁₂ : MemLp m₁ 2 μ)
        (ε : ℝ) (hε : 0 < ε)
        (heBounds : ∀ᵐ ω ∂μ, ε ≤ e ω ∧ ε ≤ 1 - e ω),
      Integrable (aipwATEScore R id e m₀ m₁ (observed R Y₀ Y)) μ ∧
      ((e =ᵐ[μ] μ[R.indicator (1 : Ω → ℝ) | G] ∨
        (m₀ =ᵐ[μ] μ[Y₀ | G] ∧ m₁ =ᵐ[μ] μ[Y | G])) →
        (∫ ω, aipwATEScore R id e m₀ m₁ (observed R Y₀ Y) ω ∂μ) =
          ∫ ω, (Y ω - Y₀ ω) ∂μ)) ∧
    (∀ (Y₀ : Ω → ℝ) (hY₀ : Measurable[mΩ] Y₀) (hY₀₂ : MemLp Y₀ 2 μ)
        (hMAR₀ : ∀ B : Set ℝ, MeasurableSet B →
          μ[(Rᶜ ∩ Y₀ ⁻¹' B).indicator (1 : Ω → ℝ) | G] =ᵐ[μ]
            μ[Rᶜ.indicator (1 : Ω → ℝ) | G] *
              μ[(Y₀ ⁻¹' B).indicator (1 : Ω → ℝ) | G])
        (hControlOverlap : ∀ᵐ ω ∂μ,
          δ ≤ 1 - μ[R.indicator (1 : Ω → ℝ) | G] ω)
        {S Θ : Type*} [MeasurableSpace S] [PseudoMetricSpace Θ]
        [MeasurableSpace Θ] [BorelSpace Θ] (ν : Measure S) [IsProbabilityMeasure ν]
        (W : ℕ → S → Ω) (hW : iIndepFun (m := fun _ => mΩ) W ν)
        (hLaw : ∀ i, @IdentDistrib S Ω Ω inferInstance mΩ mΩ (W i) id ν μ)
        (e m₀ m₁ : Θ → Ω → ℝ)
        (hATEModels : ∀ θ, StronglyMeasurable[G] (e θ) ∧
          StronglyMeasurable[G] (m₀ θ) ∧ StronglyMeasurable[G] (m₁ θ) ∧
          MemLp (m₀ θ) 2 μ ∧ MemLp (m₁ θ) 2 μ ∧
          ∃ ε > 0, ∀ᵐ ω ∂μ, ε ≤ e θ ω ∧ ε ≤ 1 - e θ ω)
        (θhat : ℕ → S → Θ) (θstar : Θ)
        (hFit : ∀ n, AEMeasurable (θhat n) ν)
        (hFitLimit : TendstoInMeasure ν θhat atTop (fun _ => θstar))
        (hATECorrectLimit : e θstar =ᵐ[μ] μ[R.indicator (1 : Ω → ℝ) | G] ∨
          (m₀ θstar =ᵐ[μ] μ[Y₀ | G] ∧ m₁ θstar =ᵐ[μ] μ[Y | G]))
        (ε : ℝ) (hε : 0 < ε)
        (hATEFittedBounds : ∀ n, ∀ᵐ s ∂ν, ∀ᵐ ω ∂μ,
          ε ≤ e (θhat n s) ω ∧ ε ≤ 1 - e (θhat n s) ω)
        (hATEPopulationContinuous : ContinuousAt
          (fun θ => ∫ ω,
            aipwATEScore R id (e θ) (m₀ θ) (m₁ θ) (observed R Y₀ Y) ω ∂μ) θstar)
        (hATEULLN : ∀ η : ℝ, 0 < η →
          Tendsto (fun n => ν {s | ∃ θ, η ≤
            |empiricalAIPWATE R Y₀ Y (e θ) (m₀ θ) (m₁ θ) W n s -
              ∫ ω, aipwATEScore R id (e θ) (m₀ θ) (m₁ θ)
                (observed R Y₀ Y) ω ∂μ|}) atTop (𝓝 0))
        (hATEEstimator : ∀ n, AEMeasurable
          (fun s => empiricalAIPWATE R Y₀ Y (e (θhat n s))
            (m₀ (θhat n s)) (m₁ (θhat n s)) W n s) ν),
      TendstoInMeasure ν
        (fun n s => empiricalAIPWATE R Y₀ Y (e (θhat n s))
          (m₀ (θhat n s)) (m₁ (θhat n s)) W n s)
        atTop (fun _ => ∫ ω, (Y ω - Y₀ ω) ∂μ))
    := by
  let : MeasurableSpace Ω := mΩ
  have hYi : Integrable Y μ := hY₂.integrable (by norm_num)
  have hmean := event_mean μ G hG R hR Y hY hYi
    (hOverlap.mono fun _ h => (hδ.trans_le h).le) hMAR
  have hpop := population μ G hG R hR Y hYi hmean
  refine ⟨hpop, ?_, ?_, ?_⟩
  · intro S Θ _ _ _ _ ν _ W _hW _hLaw π m hModels θhat θstar _hFit hFitLimit
      hCorrectLimit _ε _hε _hFittedLower hPopulationContinuous hULLN _hEstimator
    obtain ⟨hπ, hm, hm₂, ε, hε, hLower⟩ := hModels θstar
    have hlim := (hpop (π θstar) (m θstar) hπ hm hm₂ ε hε hLower).2.2.2.2.2 hCorrectLimit
    have hconv := consistency ν (fun θ n s => empiricalAIPW R Y (π θ) (m θ) W n s)
      (fun θ => ∫ ω, aipwScore R id (π θ) (m θ) Y ω ∂μ) θhat θstar
      hFitLimit hPopulationContinuous hULLN
    simpa only [hlim] using hconv
  · intro Y₀ hY₀ hY₀₂ hMAR₀ _hControlOverlap e m₀ m₁ he hm₀ hm₁ hm₀₂ hm₁₂ ε hε heBounds
    exact ate_population μ G hG R hR Y hYi hmean Y₀ hY₀ hY₀₂ hMAR₀
      e m₀ m₁ he hm₀ hm₁ hm₀₂ hm₁₂ ε hε heBounds
  · intro Y₀ hY₀ hY₀₂ hMAR₀ _hControlOverlap S Θ _ _ _ _ ν _ W _hW _hLaw e m₀ m₁
      hATEModels θhat θstar _hFit hFitLimit hATECorrectLimit _ε _hε _hATEFittedBounds
      hATEPopulationContinuous hATEULLN _hATEEstimator
    obtain ⟨he, hm₀, hm₁, hm₀₂, hm₁₂, ε, hε, hBounds⟩ := hATEModels θstar
    have hlim := (ate_population μ G hG R hR Y hYi hmean Y₀ hY₀ hY₀₂ hMAR₀
      (e θstar) (m₀ θstar) (m₁ θstar) he hm₀ hm₁ hm₀₂ hm₁₂ ε hε hBounds).2 hATECorrectLimit
    have hconv := consistency ν
      (fun θ n s => empiricalAIPWATE R Y₀ Y (e θ) (m₀ θ) (m₁ θ) W n s)
      (fun θ => ∫ ω, aipwATEScore R id (e θ) (m₀ θ) (m₁ θ) (observed R Y₀ Y) ω ∂μ)
      θhat θstar hFitLimit hATEPopulationContinuous hATEULLN
    simpa only [hlim] using hconv

end WantedExt.Biology.AIPWDoubleRobustnessWanted
