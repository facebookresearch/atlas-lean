/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Domains.Biology.StatisticalGenetics.RischRecurrenceRecurrenceRatioPi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace WantedExt.Biology.FamilialRelativeRiskExplainedWanted

open MeasureTheory
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg
open WantedExt.Biology.StatisticalGenetics.RischRecurrenceWanted

/-- The number of minor alleles in an ordered diploid genotype, as a real number. -/
def alleleCount (g : Bool × Bool) : ℝ :=
  (if g.1 then 1 else 0) + (if g.2 then 1 else 0)

/-- The log-additive score of a finite set of variants. -/
def logRiskScore {ι : Type*} (V : Finset ι) (β : ι → ℝ)
    (g : V → Bool × Bool) : ℝ :=
  ∑ i : V, β i * alleleCount (g i)

/-- The independent-locus approximation, using the existing Hardy–Weinberg offspring laws. -/
noncomputable def independentGenotypeLaw {ι : Type*} (V : Finset ι)
    (Q : ι → PMF (Bool × Bool)) : Measure (V → Bool × Bool) :=
  Measure.pi fun i : V => (offspring (Q i)).toMeasure

/-- **Proportion of familial relative risk explained by variants**: the bias-corrected
estimator is `∑ i ∈ V, p i * (1 - p i) * (βhat i ^ 2 - τ i ^ 2) / log λ`.
Here `λ > 1` is supplied by an external relative-pair disease model through Risch's existing
recurrence-risk ratio; its finite genotype type is the domain of that prerequisite, and it is
not required to be the set of variants being scored. Standard errors are nonnegative.

For Hardy–Weinberg genotypes, minor-allele counts are in `{0, 1, 2}` and have variance
`2 * p i * (1 - p i)`. In the independent-locus approximation the variance of the log-additive
score is `∑ i ∈ V, 2 * p i * (1 - p i) * β i ^ 2`. Thus the numerator estimates the target
`∑ i ∈ V, p i * (1 - p i) * β i ^ 2`, half this variance; dividing by `log λ` is interpreted as
the attributable share of log familial risk. No sampling unbiasedness or exact decomposition
of `log λ` is asserted. Approximate independence is represented by the product law used for
this model calculation, rather than a claim of exact independence of observed variants.

The estimate is negative exactly when the weighted squared estimates are smaller than the
weighted squared standard errors. For any nonempty finite variant set, admissible estimates
and standard errors can give values below zero or above one; no truncation is performed.
The variant index type need not be finite, and the estimator also covers the empty set.

Source: K. Michailidou, S. Lindstrom, J. Dennis et al., "Association analysis identifies
65 new breast cancer risk loci", Nature 551 (2017), 92–94, Methods, estimation of the
proportion of familial risk explained, https://doi.org/10.1038/nature24284. -/
public def_wanted familialRiskProportion {ι : Type*} (p : ι → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1)
    {R : Type*} [Fintype R] (π : R → ℝ) (J : R → R → ℝ) (f : R → ℝ)
    (hJ : IsPairLaw π J) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1)
    (hK : 0 < prevalence π f) (hLambda : 1 < recurrenceRatio π J f) :
    { estimate : Finset ι → (ι → ℝ) → (ι → ℝ) → ℝ //
      (∀ (V : Finset ι) (βhat τ : ι → ℝ), (∀ i ∈ V, 0 ≤ τ i) →
        estimate V βhat τ =
          (∑ i ∈ V, p i * (1 - p i) * (βhat i ^ 2 - τ i ^ 2)) /
            Real.log (recurrenceRatio π J f) ∧
        (estimate V βhat τ < 0 ↔
          (∑ i ∈ V, p i * (1 - p i) * βhat i ^ 2) <
            ∑ i ∈ V, p i * (1 - p i) * τ i ^ 2)) ∧
      (∀ (Q : ι → PMF (Bool × Bool)), (∀ i, (gamete (Q i) true).toReal = p i) →
        (∀ g : Bool × Bool, alleleCount g ∈ ({0, 1, 2} : Set ℝ)) ∧
        (∀ i, ProbabilityTheory.variance alleleCount (offspring (Q i)).toMeasure =
          2 * p i * (1 - p i)) ∧
        (∀ (V : Finset ι) (β : ι → ℝ),
          ProbabilityTheory.variance (logRiskScore V β) (independentGenotypeLaw V Q) =
            ∑ i ∈ V, 2 * p i * (1 - p i) * β i ^ 2 ∧
          (∑ i ∈ V, p i * (1 - p i) * β i ^ 2) =
            ProbabilityTheory.variance (logRiskScore V β) (independentGenotypeLaw V Q) / 2)) ∧
      (∀ V : Finset ι, V.Nonempty →
        (∃ βhat τ : ι → ℝ, (∀ i ∈ V, 0 ≤ τ i) ∧ estimate V βhat τ < 0) ∧
        (∃ βhat τ : ι → ℝ, (∀ i ∈ V, 0 ≤ τ i) ∧ 1 < estimate V βhat τ)) }

end WantedExt.Biology.FamilialRelativeRiskExplainedWanted
