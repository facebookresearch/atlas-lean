/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Bayesian.Basic

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace WantedExt.Biology.PosteriorModelPriorConversionWanted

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
theorem_wanted posterior_model_prior_conversion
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

end WantedExt.Biology.PosteriorModelPriorConversionWanted
