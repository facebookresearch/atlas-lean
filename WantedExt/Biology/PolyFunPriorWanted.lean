/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.StratifiedLDScore
public import Domains.Biology.StatisticalGenetics.FineMapping
public import Mathlib.Probability.Moments.Variance

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.PolyFunPriorWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics
open scoped NNReal ENNReal

/-- A zero effect mixed with a centered Gaussian slab. For $p \le 1$, $p$ is the slab weight. -/
noncomputable def pointNormalLaw (p σc2 : ℝ≥0) : Measure ℝ :=
  (p : ℝ≥0∞) • gaussianReal 0 σc2 + ((1 - p : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0

/-- The probability that an effect is nonzero, under a probability measure. -/
noncomputable def causalProbability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (β : Ω → ℝ) : ℝ :=
  μ.real {ω | β ω ≠ 0}

/-- **Per-SNP heritability.** The per-SNP heritability of a SNP is the variance of its effect on the standardized-genotype scale. -/
noncomputable def heritability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (β : Ω → ℝ) : ℝ :=
  variance β μ

/-- PolyFun's point-normal prior makes causal probabilities proportional to per-SNP
heritabilities, with common factor `1 / σc2`. Functional annotations are fixed conditioning
data: `p i` is the slab weight for SNP `i` at its observed annotations. The positive Gaussian
slab variance `σc2` is shared by all SNPs. Positivity excludes a degenerate slab concentrated
at zero; zero slab weights remain allowed.

The effects are centered; in any compatible existing stratified LD-score model, its raw
second moments `sigma2` therefore equal these variances. For every finite locus with positive
prior causal mass,
normalizing either causal probabilities or heritabilities gives the same prior, whose weights
sum to one (one causal SNP expected a priori). The existing single-effect posterior `pip`
is unchanged by using heritabilities as unnormalized weights. This identity applies to the
prior normalization used by SuSiE; iterative multi-effect inference is outside this statement.
Positive locus mass is the condition for probability normalization, rather than totalized
real division at zero.

Source: O. Weissbrod, F. Hormozdiari, C. Benner et al., "Functionally informed fine-mapping
and polygenic localization of complex trait heritability", Nature Genetics (2020), Results
Eq. (1) and Online Methods, "PolyFun fine-mapping method", Eq. (2),
https://doi.org/10.1038/s41588-020-00735-5. -/
public theorem_wanted causalProbability_eq_heritability_div
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : ℕ) (β : Fin M → Ω → ℝ) (p : Fin M → ℝ≥0)
    (σc2 : ℝ≥0) (hp : ∀ i, p i ≤ 1) (hσc2 : 0 < σc2)
    (hprior : ∀ i, μ.map (β i) = pointNormalLaw (p i) σc2) :
    (∀ i,
      (∫ ω, β i ω ∂μ) = 0 ∧
      causalProbability μ (β i) = (p i : ℝ) ∧
      causalProbability μ (β i) = heritability μ (β i) / (σc2 : ℝ)) ∧
    (∀ (locus : Finset (Fin M)),
      0 < ∑ i ∈ locus, causalProbability μ (β i) →
      ∃ w : FineMapping.PriorWeights locus,
        (∀ i : locus,
          w i = causalProbability μ (β i) /
            (∑ j ∈ locus, causalProbability μ (β j)) ∧
          w i = heritability μ (β i) /
            (∑ j ∈ locus, heritability μ (β j))) ∧
        (∑ i : locus, w i) = 1 ∧
        (∀ (BF : locus → ℝ) (i : locus),
          FineMapping.pip w BF i =
            FineMapping.normalizedWeightedEvidence
              (fun j : locus => heritability μ (β j)) BF i)) ∧
    (∀ (N : ℕ) (D : StratifiedLDScore.Model μ N M), D.beta = β →
      ∀ i, heritability μ (β i) = D.sigma2 i)

end WantedExt.Biology.PolyFunPriorWanted
