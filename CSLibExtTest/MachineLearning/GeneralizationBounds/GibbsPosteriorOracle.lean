/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.GibbsPosteriorOracle
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Tests for the Gibbs posterior oracle inequalities

Boolean mismatch loss with a uniform prior, data mass `3 / 4` on `true`, sample size `10000`,
temperature `100` and confidence `1 / 10`. The uniform inequality is specialized to all
Bernoulli comparators; the fixed inequality uses mass `4 / 5` on `true`. Their population
risks are evaluated explicitly.

Sources: P. Alquier, "User-friendly Introduction to PAC-Bayes Bounds", *Foundations and Trends
in Machine Learning* (2024), https://arxiv.org/abs/2110.11216; O. Catoni, *PAC-Bayesian
Supervised Classification: The Thermodynamics of Statistical Learning*, IMS (2007).
-/

@[expose] public section

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal
open MathlibExt.Probability.PACBayes

namespace MathlibExtTest.ComputerScience.GibbsPosteriorOracle

private noncomputable def prior : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def dataLaw : Measure Bool :=
  bernoulliMeasure true false ⟨3 / 4, by constructor <;> norm_num⟩

private instance : IsProbabilityMeasure prior := by unfold prior; infer_instance

private instance : IsProbabilityMeasure dataLaw := by unfold dataLaw; infer_instance

private def loss (θ z : Bool) : ℝ := if θ = z then 0 else 1

private noncomputable def risk (θ : Bool) : ℝ := ∫ z, loss θ z ∂dataLaw

private noncomputable def posterior (S : Fin 10000 → Bool) : Measure Bool :=
  prior.tilted (fun θ => -(100 : ℝ) * ((10000 : ℝ)⁻¹ * ∑ i, loss θ (S i)))

private lemma comparator_kl_finite (p : unitInterval) :
    klDiv (bernoulliMeasure true false p) prior ≠ ⊤ := by
  apply klDiv_ne_top
  · intro s hs
    have hempty : s = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hle : prior {x} ≤ prior s := measure_mono (Set.singleton_subset_iff.mpr hx)
      have hpos : prior {x} ≠ 0 := by
        intro hz
        have hr : prior.real {x} = 1 / 2 := by
          cases x <;> norm_num [prior, bernoulliMeasure_real_apply]
        rw [measureReal_def, hz, ENNReal.toReal_zero] at hr
        norm_num at hr
      exact hpos (le_antisymm (hs ▸ hle) bot_le)
    simp [hempty]
  · exact integrable_bernoulliMeasure _ _ _ _

private lemma risk_eq (θ : Bool) : risk θ = if θ then 1 / 4 else 3 / 4 := by
  cases θ <;> norm_num [risk, dataLaw, loss, integral_bernoulliMeasure]

private lemma comparator_risk (p : unitInterval) :
    ∫ θ, risk θ ∂(bernoulliMeasure true false p) = 3 / 4 - (p : ℝ) / 2 := by
  rw [integral_bernoulliMeasure]
  simp only [risk_eq, Bool.false_eq_true, ↓reduceIte, smul_eq_mul]
  ring

example :
    (Measure.pi fun _ : Fin 10000 => dataLaw)
      {S | ¬ ∀ p : unitInterval,
        ∫ θ, risk θ ∂(posterior S) ≤ 3 / 4 - (p : ℝ) / 2
          + 2 * (klDiv (bernoulliMeasure true false p) prior).toReal / 100
          + 1 / 400 + Real.log 20 / 50} ≤ ENNReal.ofReal (1 / 10) := by
  have h := (gibbsPosterior_oracle_inequalities prior dataLaw
    (ℓ := loss) (measurable_of_countable _) (fun θ z => by
      unfold loss; split_ifs <;> norm_num) (m := 10000) (by norm_num)
    (lam := 100) (δ := 1 / 10) (by norm_num) (by norm_num)).1
  refine (measure_mono ?_).trans h
  intro S hbad hgood
  apply hbad
  intro p
  have hp := hgood (bernoulliMeasure true false p) inferInstance (comparator_kl_finite p)
  change ∫ θ, risk θ ∂(posterior S) ≤
    ∫ θ, risk θ ∂(bernoulliMeasure true false p)
      + 2 * (klDiv (bernoulliMeasure true false p) prior).toReal / 100
      + 100 / (4 * (10000 : ℝ)) + 2 * Real.log (2 / (1 / 10)) / 100 at hp
  rw [comparator_risk] at hp
  convert hp using 1
  norm_num
  ring

example :
    let Q := bernoulliMeasure true false ⟨4 / 5, by constructor <;> norm_num⟩
    (Measure.pi fun _ : Fin 10000 => dataLaw)
      {S | ¬ (∫ θ, risk θ ∂(posterior S) ≤ 7 / 20 + (klDiv Q prior).toReal / 100
        + 1 / 400 + Real.log 20 / 50)} ≤ ENNReal.ofReal (1 / 10) := by
  dsimp only
  have h := (gibbsPosterior_oracle_inequalities prior dataLaw
    (ℓ := loss) (measurable_of_countable _) (fun θ z => by
      unfold loss; split_ifs <;> norm_num) (m := 10000) (by norm_num)
    (lam := 100) (δ := 1 / 10) (by norm_num) (by norm_num)).2
    (bernoulliMeasure true false ⟨4 / 5, by constructor <;> norm_num⟩) inferInstance
    (comparator_kl_finite _)
  change (Measure.pi fun _ : Fin 10000 => dataLaw)
    {S | ¬ (∫ θ, risk θ ∂(posterior S) ≤
      ∫ θ, risk θ ∂(bernoulliMeasure true false ⟨4 / 5, by constructor <;> norm_num⟩)
        + (klDiv (bernoulliMeasure true false ⟨4 / 5, by constructor <;> norm_num⟩)
          prior).toReal / 100 + 100 / (4 * (10000 : ℝ))
        + 2 * Real.log (2 / (1 / 10)) / 100)} ≤ ENNReal.ofReal (1 / 10) at h
  have er : (3 : ℝ) / 4 - (4 / 5) / 2 = 7 / 20 := by norm_num
  have em : (100 : ℝ) / (4 * 10000) = 1 / 400 := by norm_num
  have el : 2 * Real.log (2 / (1 / 10)) / 100 = Real.log 20 / 50 := by norm_num; ring
  simpa only [comparator_risk, Subtype.coe_mk, er, em, el] using h

end MathlibExtTest.ComputerScience.GibbsPosteriorOracle

end
