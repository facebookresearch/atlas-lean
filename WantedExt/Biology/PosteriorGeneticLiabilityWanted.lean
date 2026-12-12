/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.PosteriorGeneticLiability
public import Domains.Biology.StatisticalGenetics.LDScoreLiability
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.PosteriorGeneticLiabilityWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability

/-- **Posterior mean genetic liability given observed case-control status and family history.**
For the Gaussian liability-threshold model with `0 < h2 < 1`, the posterior is the conditional
expectation of offspring genetics with respect to the observed binary statuses. It is obtained
by looking up their configuration in the truncated Gaussian integral table. Observation masks
are fixed; unobserved statuses impose no constraints. Any finite number of full siblings may
be included, individually or through the event that at least one is affected. With one sibling,
`familyCovariance 1 h2` is exactly the five-coordinate model of Methods, Equation 1.

Conditional expectations agree almost everywhere. The pointwise event-conditioned identity
is asserted only for configurations of positive probability. Measurability is the background
condition needed to interpret the random vector and its observed statuses. With no family
history the case and control means are respectively `h2 * φ(t) / K` and
`-h2 * φ(t) / (1 - K)`, and the status-only posterior is affine in the case indicator.

Source: M. L. A. Hujoel, S. Gazal, P.-R. Loh, N. Patterson and A. L. Price,
“Liability threshold modeling of case-control status and family history of disease increases
association power”, Nature Genetics 52 (2020), 541–547, Results (“Overview of methods”) and
Methods (Equation 1), https://doi.org/10.1038/s41588-020-0613-6. -/
public theorem_wanted posterior_genetic_liability
    (n : ℕ) (h2 t : ℝ) (hh2_pos : 0 < h2) (hh2_lt_one : h2 < 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → FamilySpace n) (hX : Measurable X) (hmodel : HasLaw X (familyLaw n h2) μ) :
    (familyCovariance n h2).PosSemidef ∧
    (∀ i j, cov[fun ω => X ω i, fun ω => X ω j; μ] = familyCovariance n h2 i j) ∧
    HasLaw (fun ω => X ω 1) (gaussianReal 0 h2.toNNReal) μ ∧
    HasLaw (fun ω => X ω 0) (gaussianReal 0 (1 - h2).toNNReal) μ ∧
    IndepFun (fun ω => X ω 1) (fun ω => X ω 0) μ ∧
    (∀ i, HasLaw (fun ω => familyLiability n i (X ω)) (gaussianReal 0 1) μ) ∧
    μ.real {ω | t ≤ familyLiability n 0 (X ω)} = prevalence t ∧
    prevalence t = 1 - cdf (gaussianReal 0 1) t ∧
    (∀ (observed : Fin (n + 3) → Bool) (observeSiblingAggregate : Bool),
      condExp (MeasurableSpace.comap
        (fun ω => observedStatuses n t observed observeSiblingAggregate (X ω)) ⊤)
        μ (fun ω => X ω 1) =ᵐ[μ]
      fun ω => posteriorTable n h2 t
        (observedStatuses n t observed observeSiblingAggregate (X ω))) ∧
    (∀ c : StatusConfiguration n, μ (X ⁻¹' statusEvent n t c) ≠ 0 →
      IsProbabilityMeasure (cond μ (X ⁻¹' statusEvent n t c)) ∧
      (∫ ω, X ω 1 ∂cond μ (X ⁻¹' statusEvent n t c)) = posteriorTable n h2 t c) ∧
    (∫ ω, X ω 1 ∂cond μ {ω | t ≤ familyLiability n 0 (X ω)}) =
      h2 * thresholdDensity t / prevalence t ∧
    (∫ ω, X ω 1 ∂cond μ {ω | familyLiability n 0 (X ω) < t}) =
      -(h2 * thresholdDensity t) / (1 - prevalence t) ∧
    (condExp (MeasurableSpace.comap
      (caseInd (fun ω => familyLiability n 0 (X ω)) t) (borel ℝ))
      μ (fun ω => X ω 1) =ᵐ[μ]
      fun ω => -(h2 * thresholdDensity t) / (1 - prevalence t) +
        (h2 * thresholdDensity t / (prevalence t * (1 - prevalence t))) *
          caseInd (fun ω => familyLiability n 0 (X ω)) t ω)

end WantedExt.Biology.StatisticalGenetics.PosteriorGeneticLiabilityWanted
