/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.FineMapping

/-! # eCAVIAR colocalization posterior probability -/

@[expose] public section

namespace WantedExt.Biology.EcaviarColocalizationWanted

open MathlibExt.Biology.StatisticalGenetics.FineMapping
open scoped NNReal

/-- Posterior inclusion probability, marginalizing over all binary causal configurations.
The prior may assign mass to configurations with several causal variants. -/
noncomputable def inclusionProbability {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prior : PriorWeights (ι → Bool)) (likelihood : (ι → Bool) → ℝ≥0) (i : ι) : ℝ :=
  ∑ c, if c i then pip prior (fun d => (likelihood d : ℝ)) c else 0

/-- Joint posterior probability that variant `i` is causal in both studies. -/
noncomputable def clpp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prior : PriorWeights ((ι → Bool) × (ι → Bool)))
    (likelihood : ((ι → Bool) × (ι → Bool)) → ℝ≥0) (i : ι) : ℝ :=
  ∑ c, if c.1 i && c.2 i then pip prior (fun d => (likelihood d : ℝ)) c else 0

/-- For independent study samples, independent prior causal configurations, and a joint
likelihood that factors into each study's likelihood, the eCAVIAR colocalization posterior
probability is the product of the two single-study posterior inclusion probabilities.
Independent sampling and dependence only on the study's own configuration are expressed by
`hLikelihood`. The finite locus has arbitrary binary configurations, allowing multiple causal
variants and dependence among variants within either study. Likelihoods are nonnegative, and
only their prior-weighted totals at the observed statistics must be positive, so the
conditional posteriors are defined. A locus is called colocalized when some variant's CLPP
is strictly above the chosen threshold; equivalently, its product of inclusion probabilities
is strictly above that threshold.

Source: F. Hormozdiari et al., "Colocalization of GWAS and eQTL signals detects target genes",
American Journal of Human Genetics 99 (2016), 1245–1260, Material and Methods, Equations 5–8,
https://doi.org/10.1016/j.ajhg.2016.10.003. -/
public theorem_wanted clpp_eq_mul_inclusionProbability
    {ι SG SE : Type*} [Fintype ι] [DecidableEq ι]
    (priorG priorE : PriorWeights (ι → Bool))
    (priorJoint : PriorWeights ((ι → Bool) × (ι → Bool)))
    (likelihoodG : SG → (ι → Bool) → ℝ≥0)
    (likelihoodE : SE → (ι → Bool) → ℝ≥0)
    (likelihoodJoint : SG → SE → ((ι → Bool) × (ι → Bool)) → ℝ≥0)
    (sG : SG) (sE : SE) (threshold : ℝ)
    (hPrior : ∀ cG cE, priorJoint (cG, cE) = priorG cG * priorE cE)
    (hLikelihood : ∀ cG cE,
      likelihoodJoint sG sE (cG, cE) = likelihoodG sG cG * likelihoodE sE cE)
    (hEvidenceG : 0 < ∑ c, priorG c * (likelihoodG sG c : ℝ))
    (hEvidenceE : 0 < ∑ c, priorE c * (likelihoodE sE c : ℝ)) :
    (∀ i, clpp priorJoint (likelihoodJoint sG sE) i =
      inclusionProbability priorG (likelihoodG sG) i *
        inclusionProbability priorE (likelihoodE sE) i) ∧
    ((∃ i, threshold < clpp priorJoint (likelihoodJoint sG sE) i) ↔
      ∃ i, threshold < inclusionProbability priorG (likelihoodG sG) i *
        inclusionProbability priorE (likelihoodE sE) i)

end WantedExt.Biology.EcaviarColocalizationWanted
