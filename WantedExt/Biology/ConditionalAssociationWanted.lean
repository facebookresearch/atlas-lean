/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.FineMapping
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace WantedExt.Biology.ConditionalAssociationWanted

open MathlibExt.Biology.StatisticalGenetics.FineMapping

/-- Let `e i = normalizedWeightedEvidence π BF i`. The conditional posterior is
`e 3 / (e 1 + e 3)`: the weight for both diseases divided by the combined weight for disease 1
only and both diseases. The indices `0, 1, 2, 3` denote neither disease, disease 1 only, disease 2
only, and both diseases, respectively. -/
noncomputable def conditionalPosterior (π BF : Fin 4 → ℝ) : ℝ :=
  normalizedWeightedEvidence π BF 3 /
    (normalizedWeightedEvidence π BF 1 + normalizedWeightedEvidence π BF 3)

/-- For one SNP, positive normalized priors and positive disease-specific Bayes factors,
the posterior of disease 2 conditional on disease 1 is `π₁₂ φ₂ / (π₁ + π₁₂ φ₂)`.
It is independent of the positive disease-1 Bayes factor, strictly increasing in the
positive disease-2 Bayes factor, and exceeds `τ ∈ (0, 1)` exactly when
`φ₂ > (τ / (1 - τ)) * (π₁ / π₁₂)`. For `π₁ = π₂ = 10⁻⁴` and `π₁₂ = 10⁻⁵`,
it exceeds `0.9` exactly when `φ₂ > 90`.

Bayes factors favor association and use each disease's data alone; `wakefieldABF` is
one example. Independent case–control data sets with no shared controls are represented
by `h_independent`, the product Bayes factor for association with both diseases.

The cited Online Methods give the independent-data Bayes factors and the conditional ratio
`PP₁₂ / (PP₁ + PP₁₂)`. The monotonicity and Bayes-factor thresholds stated here are algebraic
consequences.

Source: S. Onengut-Gumuscu, W.-M. Chen, O. Burren et al., "Fine mapping of type 1 diabetes
susceptibility loci and evidence for colocalization of causal variants with lymphoid gene
enhancers", Nature Genetics 47 (2015), Online Methods, "Evidence for T1D association
conditional on genome-wide significant association in another autoimmune disease",
https://doi.org/10.1038/ng.3245. -/
public theorem_wanted conditionalPosterior_eq (π BF : Fin 4 → ℝ)
    (hπ : ∀ h, 0 < π h) (hπ_sum : ∑ h, π h = 1)
    (h_null : BF 0 = 1) (hφ1 : 0 < BF 1) (hφ2 : 0 < BF 2)
    (h_independent : BF 3 = BF 1 * BF 2) :
    conditionalPosterior π BF = π 3 * BF 2 / (π 1 + π 3 * BF 2) ∧
    (∀ φ1' : ℝ, 0 < φ1' →
      conditionalPosterior π ![1, φ1', BF 2, φ1' * BF 2] = conditionalPosterior π BF) ∧
    StrictMonoOn
      (fun φ2 : ℝ => conditionalPosterior π ![1, BF 1, φ2, BF 1 * φ2]) (Set.Ioi 0) ∧
    (∀ τ : ℝ, 0 < τ → τ < 1 →
      (τ < conditionalPosterior π BF ↔ τ / (1 - τ) * (π 1 / π 3) < BF 2)) ∧
    (π 1 = 1 / 10000 → π 2 = 1 / 10000 → π 3 = 1 / 100000 →
      ((9 : ℝ) / 10 < conditionalPosterior π BF ↔ 90 < BF 2))

end WantedExt.Biology.ConditionalAssociationWanted
