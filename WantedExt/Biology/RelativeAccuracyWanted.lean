/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace WantedExt.Biology.RelativeAccuracyWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

/-- A minor-allele count on the population-specific standardized scale. -/
def standardizedGenotype (p x : ℝ) : ℝ :=
  (x - 2 * p) / Real.sqrt (2 * p * (1 - p))

/-- Covariance matrix of one pair of standardized causal effects.
Population indices `0, 1` represent populations `1, 2` in the source. -/
def effectCovariance (MC : ℕ) (h : Fin 2 → ℝ) (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun l m => (if l = m then h l ^ 2 else ρ * h l * h m) / MC

/-- The LD and allele-frequency factor in the ratio of expected score–trait covariances. -/
def taggingRatio (MC MT : ℕ) (p : Fin MT → Fin 2 → ℝ)
    (r : Fin MC → Fin MT → Fin 2 → ℝ) : ℝ :=
  (∑ k, Real.sqrt (p k 1 * (1 - p k 1) / (p k 0 * (1 - p k 0))) *
    (∑ j, r j k 0 * r j k 1)) / (∑ k, ∑ j, r j k 0 ^ 2)

/-- The idealized additive model, with an effect law separate from the genotype laws.
The shared causal index allows an effect to vanish in either population. `h l` is the
nonnegative square root of heritability. Selection of score SNPs is treated as fixed context;
score SNPs have exactly zero pairwise LD in this idealization. -/
structure Model (Ω Ξ : Type*) [MeasurableSpace Ω] [MeasurableSpace Ξ] (MC MT : ℕ) where
  causalCount_pos : 0 < MC
  scoreCount_pos : 0 < MT
  μ : Measure Ω
  effects_probability : IsProbabilityMeasure μ
  ν : Fin 2 → Measure Ξ
  population_probability : ∀ l, IsProbabilityMeasure (ν l)
  beta : Fin MC → Ω → EuclideanSpace ℝ (Fin 2)
  h : Fin 2 → ℝ
  heritability_range : ∀ l, 0 ≤ h l ∧ h l ^ 2 ≤ 1
  baseline_heritability_pos : 0 < h 0
  ρ : ℝ
  effectCorrelation_range : -1 ≤ ρ ∧ ρ ≤ 1
  effectCovariance_valid : (effectCovariance MC h ρ).PosSemidef
  effects_normal : ∀ j, HasLaw (beta j) (multivariateGaussian 0 (effectCovariance MC h ρ)) μ
  effects_independent : iIndepFun beta μ
  effects_squareIntegrable : ∀ j l, MemLp (fun ω => beta j ω l) 2 μ
  p : Fin MT → Fin 2 → ℝ
  pc : Fin MC → Fin 2 → ℝ
  scoreMAF_range : ∀ k l, 0 < p k l ∧ p k l ≤ 1 / 2
  causalMAF_range : ∀ j l, 0 < pc j l ∧ pc j l ≤ 1 / 2
  x : Fin MC → Fin 2 → Ξ → ℝ
  dosage : Fin MT → Fin 2 → Ξ → ℝ
  causalCount_range : ∀ j l, ∀ᵐ ξ ∂ν l, x j l ξ ∈ ({0, 1, 2} : Set ℝ)
  scoreCount_range : ∀ k l, ∀ᵐ ξ ∂ν l, dosage k l ξ ∈ ({0, 1, 2} : Set ℝ)
  causal_squareIntegrable : ∀ j l, MemLp (x j l) 2 (ν l)
  score_squareIntegrable : ∀ k l, MemLp (dosage k l) 2 (ν l)
  causal_mean : ∀ j l, ∫ ξ, x j l ξ ∂ν l = 2 * pc j l
  score_mean : ∀ k l, ∫ ξ, dosage k l ξ ∂ν l = 2 * p k l
  causal_variance : ∀ j l, variance (x j l) (ν l) = 2 * pc j l * (1 - pc j l)
  score_variance : ∀ k l, variance (dosage k l) (ν l) = 2 * p k l * (1 - p k l)
  residual : Fin 2 → Ξ → ℝ
  residual_squareIntegrable : ∀ l, MemLp (residual l) 2 (ν l)
  residual_causal_orthogonal : ∀ j l, covariance (x j l) (residual l) (ν l) = 0
  residual_score_orthogonal : ∀ k l, covariance (dosage k l) (residual l) (ν l) = 0
  residual_variance : ∀ l, variance (residual l) (ν l) = 1 - h l ^ 2
  r : Fin MC → Fin MT → Fin 2 → ℝ
  ld : ∀ j k l, r j k l = covariance
    (fun ξ => standardizedGenotype (pc j l) (x j l ξ))
    (fun ξ => standardizedGenotype (p k l) (dosage k l ξ)) (ν l)
  score_uncorrelated : ∀ l k k', k ≠ k' →
    covariance (fun ξ => standardizedGenotype (p k l) (dosage k l ξ))
      (fun ξ => standardizedGenotype (p k' l) (dosage k' l ξ)) (ν l) = 0
  taggingDenominator_pos : 0 < ∑ k, ∑ j, r j k 0 ^ 2

/-- Population-1 marginal effects per allele, using the phenotype's own causal effects. -/
def Model.weight {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {MC MT : ℕ} (D : Model Ω Ξ MC MT) (ω : Ω) (k : Fin MT) : ℝ :=
  (∑ j, D.r j k 0 * D.beta j ω 0) / Real.sqrt (2 * D.p k 0 * (1 - D.p k 0))

/-- The additive genetic value at an effect draw. -/
def Model.geneticValue {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {MC MT : ℕ} (D : Model Ω Ξ MC MT) (l : Fin 2) (ω : Ω) (ξ : Ξ) : ℝ :=
  ∑ j, D.beta j ω l * standardizedGenotype (D.pc j l) (D.x j l ξ)

/-- The additive phenotype, including the non-genetic residual. -/
def Model.phenotype {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {MC MT : ℕ} (D : Model Ω Ξ MC MT) (l : Fin 2) (ω : Ω) (ξ : Ξ) : ℝ :=
  D.geneticValue l ω ξ + D.residual l ξ

/-- The same population-1 weights applied to allele counts in either population. -/
def Model.score {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {MC MT : ℕ} (D : Model Ω Ξ MC MT) (l : Fin 2) (ω : Ω) (ξ : Ξ) : ℝ :=
  ∑ k, D.weight ω k * D.dosage k l ξ

/-- Conditional score–phenotype covariance, with the effect draw held fixed. -/
def Model.scoreCovariance {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {MC MT : ℕ} (D : Model Ω Ξ MC MT) (l : Fin 2) (ω : Ω) : ℝ :=
  covariance (D.score l ω) (D.phenotype l ω) (D.ν l)

/-- Conditional score variance, with the effect draw held fixed. -/
def Model.scoreVariance {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {MC MT : ℕ} (D : Model Ω Ξ MC MT) (l : Fin 2) (ω : Ω) : ℝ :=
  variance (D.score l ω) (D.ν l)

/-- Squared score–phenotype correlation at an effect draw. -/
def Model.accuracySq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {MC MT : ℕ} (D : Model Ω Ξ MC MT) (l : Fin 2) (ω : Ω) : ℝ :=
  D.scoreCovariance l ω ^ 2 /
    (D.scoreVariance l ω * variance (D.phenotype l ω) (D.ν l))

/-- Relative accuracy across ancestries in the idealized marginal-weight model.
The weights are the population-1 marginal regression coefficients, without estimation noise.
Expected genetic variance is `h l ^ 2`, and expected phenotype variance is one, with residual
variance `1 - h l ^ 2`. Conditional phenotype variance is not required to be one for every
Gaussian effect draw. The exact realized accuracy identity applies to any draw with unit
phenotype variances, positive score variances and nonzero baseline covariance.

Here `C l` is the expectation over effects of the conditional score–phenotype covariance,
`V l` is the expected conditional score variance, and `A l = (C l)^2 / V l` is an accuracy
proxy for the normalized model. The covariance ratio and the four-factor formula for
`A 1 / A 0` are exact. Replacing realized covariances by their expectations is the source's
approximation for realized accuracy: no equality or error bound for that replacement is
asserted. In particular `(C l)^2` is the square of an expected covariance, not the expectation
of its square, and `A l` is not the expectation of `accuracySq l`.

Genome-wide significance and SNP selection specify the chosen fixed score panel, rather than
free p-value inputs. The candidate-causal-SNP replacement in Eq. (2) is a heuristic and is
outside this derived identity.

Source: Y. Wang, J. Guo, G. Ni, J. Yang, P. M. Visscher and L. Yengo,
"Theoretical and empirical quantification of the accuracy of polygenic scores in ancestry
divergent populations", Nature Communications 11 (2020), 3865, Eq. (1) and Supplementary
Note 1, Eqs. (1)–(5), https://doi.org/10.1038/s41467-020-17719-y. -/
public theorem_wanted relativeAccuracyAcrossAncestries
    (Ω Ξ : Type*) [MeasurableSpace Ω] [MeasurableSpace Ξ] (MC MT : ℕ)
    (D : Model Ω Ξ MC MT) :
    let C : Fin 2 → ℝ := fun l => ∫ ω, D.scoreCovariance l ω ∂D.μ
    let V : Fin 2 → ℝ := fun l => ∫ ω, D.scoreVariance l ω ∂D.μ
    let A : Fin 2 → ℝ := fun l => C l ^ 2 / V l
    (∀ k ω, D.weight ω k =
      covariance (D.dosage k 0) (D.phenotype 0 ω) (D.ν 0) /
        variance (D.dosage k 0) (D.ν 0)) ∧
    (∀ l, (∫ ω, variance (D.geneticValue l ω) (D.ν l) ∂D.μ) = D.h l ^ 2 ∧
      (∫ ω, variance (D.phenotype l ω) (D.ν l) ∂D.μ) = 1) ∧
    (0 < C 0 ∧ ∀ l, 0 < V l) ∧
    (∀ ω, (∀ l, variance (D.phenotype l ω) (D.ν l) = 1) →
      (∀ l, 0 < D.scoreVariance l ω) → D.scoreCovariance 0 ω ≠ 0 →
      D.accuracySq 1 ω / D.accuracySq 0 ω =
        (D.scoreCovariance 1 ω / D.scoreCovariance 0 ω) ^ 2 *
          (D.scoreVariance 0 ω / D.scoreVariance 1 ω)) ∧
    C 1 / C 0 = D.ρ * (D.h 1 / D.h 0) * taggingRatio MC MT D.p D.r ∧
    A 1 / A 0 = D.ρ ^ 2 * (D.h 1 ^ 2 / D.h 0 ^ 2) *
      taggingRatio MC MT D.p D.r ^ 2 * (V 0 / V 1)

end

end WantedExt.Biology.RelativeAccuracyWanted
