/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.FineMapping

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.ColocPriorSensitivityWanted

open MathlibExt.Biology.StatisticalGenetics.FineMapping

/-- **Coloc prior sensitivity without refitting.** For fixed non-negative trait Bayes factors,
the posterior under an alternative prior is the original posterior multiplied by the ratio of
regional prior probabilities, then normalized over H0–H4. The configuration evidence is the same
`colocBF bf1 bf2` for both priors, and `posterior` is the configuration-sum ratio appearing in
`colocPosterior_eq`.

Here `prior` normalizes the sums of `ColocPrior.weight` over each hypothesis, including its
number of configurations. It uses the cited null weight `1`. The support condition `hsupport`
requires the alternative prior to give zero mass to any hypothesis with zero original prior
mass. This is the domain condition implicit in dividing by the original prior: evidence for an
excluded hypothesis cannot be recovered from its original posterior. Jointly zero prior masses
contribute zero, using Lean's convention `0 / 0 = 0`. No positive Bayes-factor or nonempty-region
assumption is needed.

Source: C. Wallace, “Eliciting priors and relaxing the single causal variant assumption in
colocalisation analyses”, PLoS Genetics 16 (2020), e1008720, section “Sensitivity analysis”,
https://doi.org/10.1371/journal.pgen.1008720. -/
public theorem_wanted colocPosterior_reweight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P P' : ColocPrior ι) (bf1 bf2 : ι → ℝ)
    (hbf1 : ∀ j, 0 ≤ bf1 j) (hbf2 : ∀ j, 0 ≤ bf2 j) :
    let prior := fun (Q : ColocPrior ι) (h : ColocHypothesis) =>
      (∑ S ∈ Finset.univ.filter (fun S => colocHypothesis S = h), Q.weight S) /
        ∑ S, Q.weight S
    let posterior := fun (Q : ColocPrior ι) (h : ColocHypothesis) =>
      (∑ S ∈ Finset.univ.filter (fun S => colocHypothesis S = h),
        Q.weight S * colocBF bf1 bf2 S) / ∑ S, Q.weight S * colocBF bf1 bf2 S
    ∀ (hsupport : ∀ h, prior P h = 0 → prior P' h = 0) (h : ColocHypothesis),
      posterior P' h =
        (posterior P h * prior P' h / prior P h) /
          ∑ h', posterior P h' * prior P' h' / prior P h'

end WantedExt.Biology.ColocPriorSensitivityWanted
