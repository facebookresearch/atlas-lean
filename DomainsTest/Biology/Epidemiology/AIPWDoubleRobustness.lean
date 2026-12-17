/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.AIPWDoubleRobustness

/-!
# Tests for double robustness of augmented inverse probability weighting

The four equiprobable observations have independent response and outcome coordinates.
Both potential outcomes vary. The tests apply
`WantedExt.Biology.AIPWDoubleRobustnessWanted.doubleRobustness` with a correct propensity and
incorrect regressions, and with correct regressions and an incorrect propensity.

The private declarations
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.law`,
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.square_integrable`, and
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.integral_law` provide the probability space.
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.response`,
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.outcome`, and
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.control` specify the observations.
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.mar`,
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.truth_propensity`,
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.truth_outcome`, and
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.truth_control` verify the true nuisances.

## Main results

`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.missing_population` and
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.ate_population` exercise both correctness
alternatives. `DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.fitted_missing` and
`DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness.fitted_ate` derive fixed-model empirical
consistency from the corresponding uniform laws of large numbers. The examples instantiate
both alternatives with incorrect working nuisances.

Source: H. Bang and J. M. Robins, *Doubly robust estimation in missing data and causal
inference models*, Biometrics 61 (2005), 962–973,
https://doi.org/10.1111/j.1541-0420.2005.00377.x.
-/

namespace DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
open MathlibExt.Probability.Causality
open MissingOutcomes
open WantedExt.Biology.AIPWDoubleRobustnessWanted

private noncomputable def law : Measure (Bool × Bool) :=
  (4⁻¹ : ℝ≥0∞) • (Measure.dirac (false, false) + Measure.dirac (false, true) +
    Measure.dirac (true, false) + Measure.dirac (true, true))

private instance : IsProbabilityMeasure law := by
  constructor
  unfold law
  rw [smul_apply]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma square_integrable (f : Bool × Bool → ℝ) : MemLp f 2 law := by
  unfold law
  apply MemLp.smul_measure _ (by norm_num)
  apply MemLp.add_measure
  · apply MemLp.add_measure
    · apply MemLp.add_measure <;> exact memLp_dirac (by finiteness)
    · exact memLp_dirac (by finiteness)
  · exact memLp_dirac (by finiteness)

private lemma integral_law (f : Bool × Bool → ℝ) :
    (∫ ω, f ω ∂law) =
      (f (false, false) + f (false, true) + f (true, false) + f (true, true)) / 4 := by
  have hi (ω : Bool × Bool) : Integrable f (Measure.dirac ω) :=
    (memLp_dirac (p := 2) (by finiteness)).integrable (by norm_num)
  rw [law, integral_smul_measure]
  rw [integral_add_measure (((hi _).add_measure (hi _)).add_measure (hi _)) (hi _),
    integral_add_measure ((hi _).add_measure (hi _)) (hi _), integral_add_measure (hi _) (hi _)]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private def response : Set (Bool × Bool) := {ω | ω.1 = true}

private def outcome (ω : Bool × Bool) : ℝ := if ω.2 then 3 else 1

private def control (ω : Bool × Bool) : ℝ := if ω.2 then 2 else 0

private lemma mar (a b : ℝ) (R : Set (Bool × Bool))
    (hR : R = response ∨ R = responseᶜ) :
    ∀ B : Set ℝ, MeasurableSet B →
      law[(R ∩ (fun ω => if ω.2 then a else b) ⁻¹' B).indicator (1 : Bool × Bool → ℝ) | ⊥] =ᵐ[law]
        law[R.indicator (1 : Bool × Bool → ℝ) | ⊥] *
          law[((fun ω => if ω.2 then a else b) ⁻¹' B).indicator (1 : Bool × Bool → ℝ) | ⊥] := by
  intro B _hB
  simp only [condExp_bot, integral_law]
  apply Filter.Eventually.of_forall
  intro ω
  rcases hR with rfl | rfl <;>
    by_cases ha : a ∈ B <;> by_cases hb : b ∈ B <;>
    norm_num [response, ha, hb]

private lemma truth_propensity : law[response.indicator (1 : Bool × Bool → ℝ) | ⊥] =
    fun _ => (1 / 2 : ℝ) := by
  simp [condExp_bot, integral_law, response]
  norm_num

private lemma truth_outcome : law[outcome | ⊥] = fun _ => (2 : ℝ) := by
  simp [condExp_bot, integral_law, outcome]
  norm_num

private lemma truth_control : law[control | ⊥] = fun _ => (1 : ℝ) := by
  simp [condExp_bot, integral_law, control]
  norm_num

private lemma missing_population (π m : ℝ) (hπ : 0 < π)
    (hc : π = 1 / 2 ∨ m = 2) :
    (∫ ω, aipwScore response id (fun _ => π) (fun _ => m) outcome ω ∂law) = 2 := by
  have h := doubleRobustness.{0, 0, 0, 0, 0} law ⊥ bot_le response
    (by exact MeasurableSet.of_discrete)
    outcome (measurable_of_finite _) (square_integrable _) (mar 3 1 response (Or.inl rfl))
    (1 / 2) (by norm_num) (by rw [truth_propensity]; exact .of_forall fun _ => le_rfl)
  have hi := (h.1 (fun _ => π) (fun _ => m) stronglyMeasurable_const
    stronglyMeasurable_const (square_integrable _) π hπ (.of_forall fun _ => le_rfl)).2.2.2.2.2
  have hcorrect : (fun _ : Bool × Bool => π) =ᵐ[law]
      law[response.indicator (1 : Bool × Bool → ℝ) | ⊥] ∨
      (fun _ : Bool × Bool => m) =ᵐ[law] law[outcome | ⊥] := by
    rw [truth_propensity, truth_outcome]
    exact hc.imp (fun hp => .of_forall fun _ => hp) (fun hm => .of_forall fun _ => hm)
  have hy : (∫ ω, outcome ω ∂law) = 2 := by rw [integral_law]; norm_num [outcome]
  exact (hi hcorrect).trans hy

example : (∫ ω, aipwScore response id (fun _ => 1 / 2) (fun _ => 0) outcome ω ∂law) = 2 :=
  missing_population (1 / 2) 0 (by norm_num) (Or.inl rfl)

example : (∫ ω, aipwScore response id (fun _ => 1 / 4) (fun _ => 2) outcome ω ∂law) = 2 :=
  missing_population (1 / 4) 2 (by norm_num) (Or.inr rfl)

private lemma ate_population (e m₀ m₁ : ℝ) (he : 0 < e) (he₁ : e < 1)
    (hc : e = 1 / 2 ∨ (m₀ = 1 ∧ m₁ = 2)) :
    (∫ ω, aipwATEScore response id (fun _ => e) (fun _ => m₀) (fun _ => m₁)
      (observed response control outcome) ω ∂law) = 1 := by
  have h := doubleRobustness.{0, 0, 0, 0, 0} law ⊥ bot_le response
    (by exact MeasurableSet.of_discrete)
    outcome (measurable_of_finite _) (square_integrable _) (mar 3 1 response (Or.inl rfl))
    (1 / 2) (by norm_num) (by rw [truth_propensity]; exact .of_forall fun _ => le_rfl)
  have hi := h.2.2.1 control (measurable_of_finite _) (square_integrable _)
    (mar 2 0 responseᶜ (Or.inr rfl))
    (by rw [truth_propensity]; exact .of_forall fun _ => by norm_num)
    (fun _ => e) (fun _ => m₀) (fun _ => m₁) stronglyMeasurable_const stronglyMeasurable_const
    stronglyMeasurable_const (square_integrable _) (square_integrable _) (min e (1 - e))
    (lt_min he (sub_pos.mpr he₁)) (.of_forall fun _ => ⟨min_le_left _ _, min_le_right _ _⟩)
  have hcorrect : (fun _ : Bool × Bool => e) =ᵐ[law]
      law[response.indicator (1 : Bool × Bool → ℝ) | ⊥] ∨
      ((fun _ : Bool × Bool => m₀) =ᵐ[law] law[control | ⊥] ∧
        (fun _ : Bool × Bool => m₁) =ᵐ[law] law[outcome | ⊥]) := by
    rw [truth_propensity, truth_outcome, truth_control]
    exact hc.imp (fun hp => .of_forall fun _ => hp)
      (fun hm => ⟨.of_forall fun _ => hm.1, .of_forall fun _ => hm.2⟩)
  have hy : (∫ ω, outcome ω - control ω ∂law) = 1 := by
    rw [integral_law]
    norm_num [outcome, control]
  exact (hi.2 hcorrect).trans hy

example : (∫ ω, aipwATEScore response id (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0)
    (observed response control outcome) ω ∂law) = 1 :=
  ate_population (1 / 2) 0 0 (by norm_num) (by norm_num) (Or.inl rfl)

example : (∫ ω, aipwATEScore response id (fun _ => 1 / 4) (fun _ => 1) (fun _ => 2)
    (observed response control outcome) ω ∂law) = 1 :=
  ate_population (1 / 4) 1 2 (by norm_num) (by norm_num) (Or.inr ⟨rfl, rfl⟩)

private lemma fitted_missing (π m : ℝ) (hπ : 0 < π)
    (hc : π = 1 / 2 ∨ m = 2) {S : Type} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (W : ℕ → S → Bool × Bool)
    (hW : iIndepFun W ν) (hLaw : ∀ i, IdentDistrib (W i) id ν law)
    (hULLN : ∀ η : ℝ, 0 < η →
      Tendsto (fun n => ν {s | η ≤ |empiricalAIPW response outcome (fun _ => π) (fun _ => m) W n s -
        ∫ ω, aipwScore response id (fun _ => π) (fun _ => m) outcome ω ∂law|}) atTop (𝓝 0))
    (hEstimator : ∀ n, AEMeasurable
      (fun s => empiricalAIPW response outcome (fun _ => π) (fun _ => m) W n s) ν) :
    TendstoInMeasure ν
      (fun n s => empiricalAIPW response outcome (fun _ => π) (fun _ => m) W n s)
      atTop (fun _ => (2 : ℝ)) := by
  have h := (doubleRobustness.{0, 0, 0, 0, 0} law ⊥ bot_le response
    (by exact MeasurableSet.of_discrete) outcome (measurable_of_finite _) (square_integrable _)
    (mar 3 1 response (Or.inl rfl)) (1 / 2) (by norm_num)
    (by rw [truth_propensity]; exact .of_forall fun _ => le_rfl)).2.1 (S := S) (Θ := ℝ)
  have hFitLimit : TendstoInMeasure ν (fun (_ : ℕ) (_ : S) => (0 : ℝ))
      atTop (fun _ => (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_dist]
    intro η hη
    simp [not_le_of_gt hη]
  have hcorrect : (fun _ : Bool × Bool => π) =ᵐ[law]
      law[response.indicator (1 : Bool × Bool → ℝ) | ⊥] ∨
      (fun _ : Bool × Bool => m) =ᵐ[law] law[outcome | ⊥] := by
    rw [truth_propensity, truth_outcome]
    exact hc.imp (fun hp => .of_forall fun _ => hp) (fun hm => .of_forall fun _ => hm)
  have hconv := h ν W hW hLaw (fun _ : ℝ => fun _ => π) (fun _ : ℝ => fun _ => m)
    (fun _ => ⟨stronglyMeasurable_const, stronglyMeasurable_const, square_integrable _,
      π, hπ, .of_forall fun _ => le_rfl⟩)
    (fun _ _ => (0 : ℝ)) 0 (fun _ => measurable_const.aemeasurable) hFitLimit hcorrect
    π hπ (fun _ => .of_forall fun _ => .of_forall fun _ => le_rfl)
    continuous_const.continuousAt (fun η hη => by simpa using hULLN η hη) hEstimator
  have hy : (∫ ω, outcome ω ∂law) = 2 := by rw [integral_law]; norm_num [outcome]
  simpa only [hy] using hconv

example (b : Bool) {S : Type} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (W : ℕ → S → Bool × Bool) (hW : iIndepFun W ν)
    (hLaw : ∀ i, IdentDistrib (W i) id ν law)
    (hULLN : ∀ η : ℝ, 0 < η →
      Tendsto (fun n => ν {s | η ≤
        |empiricalAIPW response outcome (fun _ => if b then 1 / 2 else 1 / 4)
          (fun _ => if b then 0 else 2) W n s -
          ∫ ω, aipwScore response id (fun _ => if b then 1 / 2 else 1 / 4)
            (fun _ => if b then 0 else 2) outcome ω ∂law|}) atTop (𝓝 0))
    (hEstimator : ∀ n, AEMeasurable
      (fun s => empiricalAIPW response outcome (fun _ => if b then 1 / 2 else 1 / 4)
        (fun _ => if b then 0 else 2) W n s) ν) :
    TendstoInMeasure ν
      (fun n s => empiricalAIPW response outcome (fun _ => if b then 1 / 2 else 1 / 4)
        (fun _ => if b then 0 else 2) W n s) atTop (fun _ => (2 : ℝ)) :=
  fitted_missing _ _ (by cases b <;> norm_num) (by cases b <;> simp) ν W hW hLaw hULLN hEstimator

private lemma fitted_ate (e m₀ m₁ : ℝ) (he : 0 < e) (he₁ : e < 1)
    (hc : e = 1 / 2 ∨ (m₀ = 1 ∧ m₁ = 2)) {S : Type} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (W : ℕ → S → Bool × Bool)
    (hW : iIndepFun W ν) (hLaw : ∀ i, IdentDistrib (W i) id ν law)
    (hULLN : ∀ η : ℝ, 0 < η →
      Tendsto (fun n => ν {s | η ≤
        |empiricalAIPWATE response control outcome (fun _ => e) (fun _ => m₀) (fun _ => m₁) W n s -
          ∫ ω, aipwATEScore response id (fun _ => e) (fun _ => m₀) (fun _ => m₁)
            (observed response control outcome) ω ∂law|}) atTop (𝓝 0))
    (hEstimator : ∀ n, AEMeasurable
      (fun s => empiricalAIPWATE response control outcome (fun _ => e)
        (fun _ => m₀) (fun _ => m₁) W n s) ν) :
    TendstoInMeasure ν
      (fun n s => empiricalAIPWATE response control outcome (fun _ => e)
        (fun _ => m₀) (fun _ => m₁) W n s) atTop (fun _ => (1 : ℝ)) := by
  have h := (doubleRobustness.{0, 0, 0, 0, 0} law ⊥ bot_le response
    (by exact MeasurableSet.of_discrete) outcome (measurable_of_finite _) (square_integrable _)
    (mar 3 1 response (Or.inl rfl)) (1 / 2) (by norm_num)
    (by rw [truth_propensity]; exact .of_forall fun _ => le_rfl)).2.2.2
    control (measurable_of_finite _) (square_integrable _) (mar 2 0 responseᶜ (Or.inr rfl))
    (by rw [truth_propensity]; exact .of_forall fun _ => by norm_num) (S := S) (Θ := ℝ)
  have hFitLimit : TendstoInMeasure ν (fun (_ : ℕ) (_ : S) => (0 : ℝ))
      atTop (fun _ => (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_dist]
    intro η hη
    simp [not_le_of_gt hη]
  have hcorrect : (fun _ : Bool × Bool => e) =ᵐ[law]
      law[response.indicator (1 : Bool × Bool → ℝ) | ⊥] ∨
      ((fun _ : Bool × Bool => m₀) =ᵐ[law] law[control | ⊥] ∧
        (fun _ : Bool × Bool => m₁) =ᵐ[law] law[outcome | ⊥]) := by
    rw [truth_propensity, truth_outcome, truth_control]
    exact hc.imp (fun hp => .of_forall fun _ => hp)
      (fun hm => ⟨.of_forall fun _ => hm.1, .of_forall fun _ => hm.2⟩)
  have hconv := h ν W hW hLaw (fun _ : ℝ => fun _ => e) (fun _ : ℝ => fun _ => m₀)
    (fun _ : ℝ => fun _ => m₁)
    (fun _ => ⟨stronglyMeasurable_const, stronglyMeasurable_const, stronglyMeasurable_const,
      square_integrable _, square_integrable _, min e (1 - e), lt_min he (sub_pos.mpr he₁),
      .of_forall fun _ => ⟨min_le_left _ _, min_le_right _ _⟩⟩)
    (fun _ _ => (0 : ℝ)) 0 (fun _ => measurable_const.aemeasurable) hFitLimit hcorrect
    (min e (1 - e)) (lt_min he (sub_pos.mpr he₁))
    (fun _ => .of_forall fun _ => .of_forall fun _ => ⟨min_le_left _ _, min_le_right _ _⟩)
    continuous_const.continuousAt (fun η hη => by simpa using hULLN η hη) hEstimator
  have hy : (∫ ω, outcome ω - control ω ∂law) = 1 := by
    rw [integral_law]
    norm_num [outcome, control]
  simpa only [hy] using hconv

example (b : Bool) {S : Type} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (W : ℕ → S → Bool × Bool) (hW : iIndepFun W ν)
    (hLaw : ∀ i, IdentDistrib (W i) id ν law)
    (hULLN : ∀ η : ℝ, 0 < η →
      Tendsto (fun n => ν {s | η ≤
        |empiricalAIPWATE response control outcome (fun _ => if b then 1 / 2 else 1 / 4)
          (fun _ => if b then 0 else 1) (fun _ => if b then 0 else 2) W n s -
          ∫ ω, aipwATEScore response id (fun _ => if b then 1 / 2 else 1 / 4)
            (fun _ => if b then 0 else 1) (fun _ => if b then 0 else 2)
            (observed response control outcome) ω ∂law|}) atTop (𝓝 0))
    (hEstimator : ∀ n, AEMeasurable
      (fun s => empiricalAIPWATE response control outcome (fun _ => if b then 1 / 2 else 1 / 4)
        (fun _ => if b then 0 else 1) (fun _ => if b then 0 else 2) W n s) ν) :
    TendstoInMeasure ν
      (fun n s => empiricalAIPWATE response control outcome (fun _ => if b then 1 / 2 else 1 / 4)
        (fun _ => if b then 0 else 1) (fun _ => if b then 0 else 2) W n s)
      atTop (fun _ => (1 : ℝ)) :=
  fitted_ate _ _ _ (by cases b <;> norm_num) (by cases b <;> norm_num) (by cases b <;> simp)
    ν W hW hLaw hULLN hEstimator

end DomainsTest.Biology.Epidemiology.AIPWDoubleRobustness
