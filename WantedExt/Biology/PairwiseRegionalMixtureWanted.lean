/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.FineMapping
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Extr

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.PairwiseRegionalMixtureWanted

open MathlibExt.Biology.StatisticalGenetics.FineMapping
open Convexity
open scoped BigOperators

/-- Marginal density of one block under the five-model mixture. -/
noncomputable def regionalMixtureLikelihood {M : ℕ}
    (L : Fin M → ColocHypothesis → ℝ) (Θ : ColocHypothesis → ℝ) (i : Fin M) : ℝ :=
  ∑ j, Θ j * L i j

/-- Genome density obtained by marginalizing the independent latent block models.
`L i j` is the model-`j` density at the observed, overlap-corrected two-trait statistics. -/
noncomputable def genomeMixtureLikelihood {M : ℕ}
    (L : Fin M → ColocHypothesis → ℝ) (Θ : ColocHypothesis → ℝ) : ℝ :=
  ∑ z : Fin M → ColocHypothesis, ∏ i, Θ (z i) * L i (z i)

/-- Regional Bayes factor against the model affecting neither trait. -/
noncomputable def regionalBayesFactor {M : ℕ}
    (L : Fin M → ColocHypothesis → ℝ) (i : Fin M) (j : ColocHypothesis) : ℝ :=
  L i j / L i .h0

/-- Log density relative to the genome-wide null density. -/
noncomputable def relativeLogLikelihood {M : ℕ}
    (L : Fin M → ColocHypothesis → ℝ) (Θ : ColocHypothesis → ℝ) : ℝ :=
  Real.log (genomeMixtureLikelihood L Θ / ∏ i, L i .h0)

/-- Regional model priors for which the observed data have positive mixture density. -/
def supportedPriors {M : ℕ} (L : Fin M → ColocHypothesis → ℝ) :
    Set (StdSimplex ℝ ColocHypothesis) :=
  {Θ | ∀ i, 0 < regionalMixtureLikelihood L Θ.weights i}

/-- Expected fraction of blocks with one shared causal variant under the latent-model prior. -/
noncomputable def expectedSharedBlockFraction (M : ℕ) (Θ : ColocHypothesis → ℝ) : ℝ :=
  (∑ z : Fin M → ColocHypothesis,
    (∏ i, Θ (z i)) * ∑ i, if z i = .h4 then (1 : ℝ) else 0) / M

/-- **Likelihood, posterior and shared-fraction identities of the pairwise regional mixture**
As defined by Pickrell et al. (2016), for a nonempty finite partition of the genome, `L i j` is the
marginal likelihood of the observed GWAS effect estimates and standard errors for two traits in
block `i`, under model `j`, including the correction for correlation caused by overlapping samples.
No independence of the two traits' statistics is assumed. The product model in
`genomeMixtureLikelihood` implements the source's approximation that genomic blocks are independent.

The five models reuse `ColocHypothesis`: `.h0` affects neither trait, `.h1` only trait 1,
`.h2` only trait 2, `.h4` has one shared causal variant, and `.h3` has two distinct causal
variants. Thus the source's model 3 is `.h4` here. The regional priors lie in `StdSimplex`;
they are probabilities of block models, rather than per-variant configuration weights.

On the support of the data, the regional density relative to the null is prior times Bayes
factor summed over the five models, the relative log-likelihood is the sum of its block
logarithms, and Bayes' normalization gives the displayed posterior model probabilities.
Nonnegative densities and positive null density are the likelihood/Bayes-factor domain;
positive mixture density is required only for the data whose log-likelihood and posterior
are evaluated. Alternative densities and individual prior probabilities may vanish.

`penalty` is the log hyperprior, up to an additive constant. A fitted prior maximizing the
hyperprior-weighted genome density also maximizes the penalized relative log-likelihood on
its support. Its `.h4` coordinate estimates the shared-block proportion: the expected
fraction of blocks assigned one shared causal variant under the fitted mixture is precisely
this coordinate. This is the mixture interpretation of detectable shared influences.

The source's displayed likelihood omits a data-dependent null factor; it is expressed here
as a relative likelihood. No particular overlap-correction or penalty formula is specified.

Source: J. K. Pickrell et al., "Detection and interpretation of shared genetic influences
on 42 human traits", Nature Genetics 48 (2016), 709–717,
doi:10.1038/ng.3570, section "Identification of genetic variants that influence pairs of
traits" and Figure 1. -/
theorem_wanted pairwise_regional_mixture (M : ℕ) (hM : 0 < M)
    (L : Fin M → ColocHypothesis → ℝ) (hL : ∀ i j, 0 ≤ L i j)
    (hnull : ∀ i, 0 < L i .h0)
    (Θ : StdSimplex ℝ ColocHypothesis) (hΘ : Θ ∈ supportedPriors L)
    (penalty : StdSimplex ℝ ColocHypothesis → ℝ)
    (fitted : StdSimplex ℝ ColocHypothesis) (hfitted : fitted ∈ supportedPriors L)
    (hfit : IsMaxOn (fun prior =>
      Real.exp (penalty prior) * genomeMixtureLikelihood L prior.weights) Set.univ fitted) :
    (∀ i, regionalBayesFactor L i .h0 = 1 ∧
      regionalMixtureLikelihood L Θ.weights i / L i .h0 =
        Θ.weights .h0 + ∑ j ∈ Finset.univ.erase ColocHypothesis.h0,
          Θ.weights j * regionalBayesFactor L i j) ∧
    relativeLogLikelihood L Θ.weights =
      ∑ i, Real.log (Θ.weights .h0 + ∑ j ∈ Finset.univ.erase ColocHypothesis.h0,
        Θ.weights j * regionalBayesFactor L i j) ∧
    (∀ i,
      (∀ j, normalizedWeightedEvidence Θ.weights (L i) j =
        Θ.weights j * regionalBayesFactor L i j /
          (Θ.weights .h0 + ∑ k ∈ Finset.univ.erase ColocHypothesis.h0,
            Θ.weights k * regionalBayesFactor L i k) ∧
        0 ≤ normalizedWeightedEvidence Θ.weights (L i) j) ∧
      ∑ j, normalizedWeightedEvidence Θ.weights (L i) j = 1) ∧
    IsMaxOn (fun prior => penalty prior +
      ∑ i, Real.log (prior.weights .h0 + ∑ j ∈ Finset.univ.erase ColocHypothesis.h0,
        prior.weights j * regionalBayesFactor L i j)) (supportedPriors L) fitted ∧
    expectedSharedBlockFraction M fitted.weights = fitted.weights .h4

end WantedExt.Biology.PairwiseRegionalMixtureWanted
