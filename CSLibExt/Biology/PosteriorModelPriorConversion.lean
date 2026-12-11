/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bayesian.Basic

/-!
# Converting posterior model probabilities between priors

For finitely many models with positive prior probabilities and positive finite
marginal likelihoods, the posterior probabilities under two priors satisfy Bayes'
rule, and the posterior under the new prior is recovered from the posterior under
the old one by reweighting with the ratio of the priors.

* `posterior_model_prior_conversion`: Bayes' rule for both priors; posterior odds
  under the new prior from the new prior odds and the likelihood ratios, hence from
  the change in prior odds and the old posterior odds; the reweighting formula; both
  posteriors sum to one; the Bayes factor `L i / L j` is the same under either prior.

The proof takes `toReal` of `bayesPosterior_apply_singleton` (the evidence is a finite
sum of positive finite terms) and finishes by real algebra.

Source: Z. Yang and B. Rannala, "Unguided species delimitation using DNA sequence data from
multiple loci", Molecular Biology and Evolution 31 (2014), 3125–3135, Discussion,
equations (1)–(2), doi:10.1093/molbev/msu279, PMCID: PMC4245825.
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExt.Biology.PosteriorModelPriorConversion

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-- Real-valued Bayes formula for finitely many models: `toReal` of
`Cslib.MachineLearning.Bayesian.bayesPosterior_apply_singleton`. Each evidence summand
is finite since the prior is finite and the likelihoods are finite by hypothesis. -/
private theorem bayesPosterior_toReal_singleton
    {ι 𝓧 : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]
    (κ : Kernel ι 𝓧) (μ : Measure ι) [IsProbabilityMeasure μ] (x : 𝓧)
    (hL : ∀ i, 0 < κ i {x} ∧ κ i {x} < ⊤) (i : ι) :
    (Cslib.MachineLearning.Bayesian.bayesPosterior κ μ x {i}).toReal
      = (μ {i}).toReal * (κ i {x}).toReal
        / ∑ k, (μ {k}).toReal * (κ k {x}).toReal := by
  have hfin : ∀ k, μ {k} * κ k {x} ≠ ⊤ := fun k =>
    ENNReal.mul_ne_top (MeasureTheory.measure_ne_top μ _) (ne_of_lt (hL k).2)
  have hE : (∑' k, μ {k} * κ k {x}).toReal
      = ∑ k, (μ {k}).toReal * (κ k {x}).toReal := by
    rw [ENNReal.tsum_toReal_eq hfin]
    simp only [ENNReal.toReal_mul]
    rw [tsum_fintype]
  rw [Cslib.MachineLearning.Bayesian.bayesPosterior_apply_singleton,
    ENNReal.toReal_div, ENNReal.toReal_mul, hE]

/-- Posterior odds for one prior: the normalizing sums cancel. Needs the prior
masses, the likelihoods and the normalizing sum to be positive. -/
private theorem posterior_odds
    {ι : Type*} [Fintype ι] {π L P : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (hL : ∀ i, 0 < L i)
    (hP : ∀ i, P i = π i * L i / ∑ k, π k * L k)
    (hS : 0 < ∑ k, π k * L k) (i j : ι) :
    P i / P j = (π i * L i) / (π j * L j) := by
  rw [hP i, hP j]
  have hSne : (∑ k, π k * L k) ≠ 0 := ne_of_gt hS
  have hjne : π j * L j ≠ 0 := ne_of_gt (mul_pos (hπ j) (hL j))
  field_simp

/-- Posterior odds under the new prior: from the new prior odds and the likelihood
ratios, hence from the change in prior odds and the old posterior odds. Needs both
priors, the likelihoods and both normalizing sums to be positive. -/
private theorem odds_convert
    {ι : Type*} [Fintype ι] {π π' L P P' : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (hπ' : ∀ i, 0 < π' i) (hL : ∀ i, 0 < L i)
    (hP : ∀ i, P i = π i * L i / ∑ k, π k * L k)
    (hP' : ∀ i, P' i = π' i * L i / ∑ k, π' k * L k)
    (hS : 0 < ∑ k, π k * L k) (hS' : 0 < ∑ k, π' k * L k) (i j : ι) :
    P' i / P' j = (π' i / π' j) * (L i / L j) ∧
      P' i / P' j = (π' i / π' j) * (π j / π i) * (P i / P j) := by
  have h1 : P' i / P' j = (π' i * L i) / (π' j * L j) :=
    posterior_odds hπ' hL hP' hS' i j
  have h2 : P i / P j = (π i * L i) / (π j * L j) :=
    posterior_odds hπ hL hP hS i j
  have hπine : π i ≠ 0 := ne_of_gt (hπ i)
  have hπjne : π j ≠ 0 := ne_of_gt (hπ j)
  have hπjne' : π' j ≠ 0 := ne_of_gt (hπ' j)
  have hLj : L j ≠ 0 := ne_of_gt (hL j)
  have hPP : π' j * L j ≠ 0 := mul_ne_zero hπjne' hLj
  have hQQ : π j * L j ≠ 0 := mul_ne_zero hπjne hLj
  refine ⟨?_, ?_⟩
  · rw [h1]
    field_simp
  · rw [h1, h2]
    field_simp

/-- The new posterior reweights the old one by `π' / π` and normalizes. Each
reweighted mass equals the new unnormalized mass divided by the old normalizing sum,
so the weights sum to the ratio of the normalizing sums. Needs the old prior masses
and both normalizing sums to be positive. -/
private theorem reweight
    {ι : Type*} [Fintype ι] {π π' L P P' : ι → ℝ}
    (hπ : ∀ i, 0 < π i)
    (hP : ∀ i, P i = π i * L i / ∑ k, π k * L k)
    (hP' : ∀ i, P' i = π' i * L i / ∑ k, π' k * L k)
    (hS : 0 < ∑ k, π k * L k) (hS' : 0 < ∑ k, π' k * L k) (i : ι) :
    P' i = ((π' i / π i) * P i) / ∑ k, (π' k / π k) * P k := by
  have hSne : (∑ k, π k * L k) ≠ 0 := ne_of_gt hS
  have hS'ne : (∑ k, π' k * L k) ≠ 0 := ne_of_gt hS'
  have hw : ∀ k, (π' k / π k) * P k = (π' k * L k) / ∑ k, π k * L k := by
    intro k
    rw [hP k]
    have hπkne : π k ≠ 0 := ne_of_gt (hπ k)
    field_simp
  have hsum : (∑ k, (π' k / π k) * P k)
      = (∑ k, π' k * L k) / ∑ k, π k * L k := by
    simp only [hw, ← Finset.sum_div]
  have hSS : (∑ k, π' k * L k) / ∑ k, π k * L k ≠ 0 :=
    div_ne_zero hS'ne hSne
  rw [hP' i, hw i, hsum]
  field_simp

/-- Each posterior sums to one: the sum of the normalized masses is the normalizing
sum divided by itself. Needs the normalizing sum to be positive. -/
private theorem sum_posterior_eq_one
    {ι : Type*} [Fintype ι] {π L P : ι → ℝ}
    (hP : ∀ i, P i = π i * L i / ∑ k, π k * L k)
    (hS : 0 < ∑ k, π k * L k) : ∑ i, P i = 1 := by
  simp only [hP, ← Finset.sum_div]
  exact div_self (ne_of_gt hS)

/-- The Bayes factor `L i / L j` is posterior odds divided by prior odds, under
either prior. Needs both priors, the likelihoods and both normalizing sums to be
positive. -/
private theorem bayes_factor
    {ι : Type*} [Fintype ι] {π π' L P P' : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (hπ' : ∀ i, 0 < π' i) (hL : ∀ i, 0 < L i)
    (hP : ∀ i, P i = π i * L i / ∑ k, π k * L k)
    (hP' : ∀ i, P' i = π' i * L i / ∑ k, π' k * L k)
    (hS : 0 < ∑ k, π k * L k) (hS' : 0 < ∑ k, π' k * L k) (i j : ι) :
    (P i / P j) / (π i / π j) = L i / L j ∧
      (P' i / P' j) / (π' i / π' j) = L i / L j := by
  have h1 : P i / P j = (π i * L i) / (π j * L j) :=
    posterior_odds hπ hL hP hS i j
  have h2 : P' i / P' j = (π' i * L i) / (π' j * L j) :=
    posterior_odds hπ' hL hP' hS' i j
  have hπine : π i ≠ 0 := ne_of_gt (hπ i)
  have hπjne : π j ≠ 0 := ne_of_gt (hπ j)
  have hπine' : π' i ≠ 0 := ne_of_gt (hπ' i)
  have hπjne' : π' j ≠ 0 := ne_of_gt (hπ' j)
  have hLj : L j ≠ 0 := ne_of_gt (hL j)
  have hQQ : π j * L j ≠ 0 := mul_ne_zero hπjne hLj
  have hPP : π' j * L j ≠ 0 := mul_ne_zero hπjne' hLj
  refine ⟨?_, ?_⟩
  · rw [h1]
    field_simp
  · rw [h2]
    field_simp

/-- **Converting posterior model probabilities between priors.** Let `ι` be a finite nonempty
type of models and `𝓧` a type of observations, both measurable spaces with measurable
singletons. Let `μ` and `μ'` be prior probability measures on `ι` assigning positive
probability to every model, and let `κ` be a kernel from `ι` to `𝓧` whose masses `κ i {x}` at
the observation `x` are positive and finite: the marginal likelihoods, after integrating out
each model's parameters and latent gene trees. Write `π i`, `π' i` and `L i` for the real
values of `μ {i}`, `μ' {i}` and `κ i {x}`, and `P i`, `P' i` for those of the singleton masses
of `bayesPosterior κ μ x` and `bayesPosterior κ μ' x`.

Then `P` and `P'` satisfy Bayes' rule, `P i = π i * L i / ∑ k, π k * L k` and likewise for
`π'`. Changing the model prior multiplies posterior odds by the change in prior odds,
`P' i / P' j = (π' i / π' j) * (L i / L j) = (π' i / π' j) * (π j / π i) * (P i / P j)`, and
recovers the new posterior by reweighting the old probabilities by `π' / π` and normalizing,
`P' i = (π' i / π i) * P i / ∑ k, (π' k / π k) * P k`. Both posteriors sum to one. Dividing
posterior odds by prior odds gives the same Bayes factor `L i / L j` under either prior.

The kernel need not be Markov: its masses at `x` encode marginal likelihood values, which
may exceed one. Finiteness ensures these masses have their usual real-valued interpretation.

Source: Z. Yang and B. Rannala, "Unguided species delimitation using DNA sequence data from
multiple loci", Molecular Biology and Evolution 31 (2014), 3125–3135, Discussion,
equations (1)–(2), doi:10.1093/molbev/msu279, PMCID: PMC4245825. -/
public theorem posterior_model_prior_conversion
    {ι 𝓧 : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]
    (κ : Kernel ι 𝓧) (μ μ' : Measure ι)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (x : 𝓧)
    (hμ : ∀ i, 0 < μ {i}) (hμ' : ∀ i, 0 < μ' {i})
    (hL : ∀ i, 0 < κ i {x} ∧ κ i {x} < ⊤) :
    let π : ι → ℝ := fun i ↦ (μ {i}).toReal
    let π' : ι → ℝ := fun i ↦ (μ' {i}).toReal
    let L : ι → ℝ := fun i ↦ (κ i {x}).toReal
    let P : ι → ℝ := fun i ↦
      (Cslib.MachineLearning.Bayesian.bayesPosterior κ μ x {i}).toReal
    let P' : ι → ℝ := fun i ↦
      (Cslib.MachineLearning.Bayesian.bayesPosterior κ μ' x {i}).toReal
    (∀ i, P i = π i * L i / ∑ k, π k * L k) ∧
    (∀ i, P' i = π' i * L i / ∑ k, π' k * L k) ∧
    (∀ i j, P' i / P' j = (π' i / π' j) * (L i / L j) ∧
      P' i / P' j = (π' i / π' j) * (π j / π i) * (P i / P j)) ∧
    (∀ i, P' i = ((π' i / π i) * P i) / ∑ k, (π' k / π k) * P k) ∧
    (∑ i, P i = 1) ∧ (∑ i, P' i = 1) ∧
    (∀ i j, (P i / P j) / (π i / π j) = L i / L j ∧
      (P' i / P' j) / (π' i / π' j) = L i / L j)
    := by
  have hπr : ∀ i, 0 < (μ {i}).toReal := fun i ↦
    ENNReal.toReal_pos (ne_of_gt (hμ i)) (MeasureTheory.measure_ne_top μ _)
  have hπr' : ∀ i, 0 < (μ' {i}).toReal := fun i ↦
    ENNReal.toReal_pos (ne_of_gt (hμ' i)) (MeasureTheory.measure_ne_top μ' _)
  have hLr : ∀ i, 0 < (κ i {x}).toReal := fun i ↦
    ENNReal.toReal_pos (ne_of_gt (hL i).1) (ne_of_lt (hL i).2)
  have hP : ∀ i, (Cslib.MachineLearning.Bayesian.bayesPosterior κ μ x {i}).toReal
      = (μ {i}).toReal * (κ i {x}).toReal
        / ∑ k, (μ {k}).toReal * (κ k {x}).toReal :=
    fun i ↦ bayesPosterior_toReal_singleton κ μ x hL i
  have hP' : ∀ i, (Cslib.MachineLearning.Bayesian.bayesPosterior κ μ' x {i}).toReal
      = (μ' {i}).toReal * (κ i {x}).toReal
        / ∑ k, (μ' {k}).toReal * (κ k {x}).toReal :=
    fun i ↦ bayesPosterior_toReal_singleton κ μ' x hL i
  have hS : 0 < ∑ k, (μ {k}).toReal * (κ k {x}).toReal :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hπr i) (hLr i)) Finset.univ_nonempty
  have hS' : 0 < ∑ k, (μ' {k}).toReal * (κ k {x}).toReal :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hπr' i) (hLr i)) Finset.univ_nonempty
  exact ⟨hP, hP', fun i j ↦ odds_convert hπr hπr' hLr hP hP' hS hS' i j,
    fun i ↦ reweight hπr hP hP' hS hS' i,
    sum_posterior_eq_one hP hS,
    sum_posterior_eq_one hP' hS',
    fun i j ↦ bayes_factor hπr hπr' hLr hP hP' hS hS' i j⟩

end CSLibExt.Biology.PosteriorModelPriorConversion
