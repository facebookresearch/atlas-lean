/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace WantedExt.Biology.DeviationRegressionModelWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- A sample median has at least half the observations on either side, including ties.
Each `Fin 3` index is a minor-allele count; every genotype group is nonempty. -/
def IsGroupMedian (n : Fin 3 → ℕ) (Y : (i : Fin 3) → Fin (n i) → ℝ)
    (median : Fin 3 → ℝ) : Prop :=
  ∀ i, 0 < n i ∧
    n i ≤ 2 * (Finset.univ.filter fun j => Y i j ≤ median i).card ∧
    n i ≤ 2 * (Finset.univ.filter fun j => median i ≤ Y i j).card

/-- The absolute deviation `|Y_ij − c_i|` of observation `j` in genotype group `i` from a group
center `c_i`. With group medians as centers (`IsGroupMedian`) these are the deviation regression
model's deviations; with group means they are Levene's. -/
def absoluteDeviation (n : Fin 3 → ℕ) (Y : (i : Fin 3) → Fin (n i) → ℝ)
    (center : Fin 3 → ℝ) (i : Fin 3) (j : Fin (n i)) : ℝ :=
  |Y i j - center i|

/-- The residual in `Zᵢⱼ = η₀ + η₁ dosageᵢⱼ + eᵢⱼ`.
Allele-count regression is the instance `dosage i j = (i.val : ℝ)`. -/
def drmResidual (n : Fin 3 → ℕ) (Y dosage : (i : Fin 3) → Fin (n i) → ℝ)
    (median : Fin 3 → ℝ) (η₀ η₁ : ℝ) (i : Fin 3) (j : Fin (n i)) : ℝ :=
  absoluteDeviation n Y median i j - (η₀ + η₁ * dosage i j)

/-- Ordinary least squares fits the absolute deviations; only the regression residuals
are squared in the fitting objective. Dosages are real-valued regressors. -/
def IsDRMFit (n : Fin 3 → ℕ) (Y dosage : (i : Fin 3) → Fin (n i) → ℝ)
    (median : Fin 3 → ℝ) (η₀ η₁ : ℝ) : Prop :=
  IsGroupMedian n Y median ∧
    ∀ a b : ℝ,
      (∑ i, ∑ j, (drmResidual n Y dosage median η₀ η₁ i j) ^ 2) ≤
        ∑ i, ∑ j, (drmResidual n Y dosage median a b i j) ^ 2

/-- DRM tests this zero-slope null; rejection is the proposed variance-QTL signal. -/
def drmNull (η₁ : ℝ) : Prop := η₁ = 0

/-- The one-way ANOVA loss of the deviations, `Σᵢ Σⱼ (|Y_ij − c_i| − μ_i)²`, for group centers
`c_i` and arbitrary group values `μ_i`. Brown–Forsythe takes the group medians as centers. -/
def groupANOVALoss (n : Fin 3 → ℕ) (Y : (i : Fin 3) → Fin (n i) → ℝ)
    (center groupMean : Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, (absoluteDeviation n Y center i j - groupMean i) ^ 2

/-- The one-way ANOVA null equates the group means of the deviations. -/
def groupANOVANull (groupMean : Fin 3 → ℝ) : Prop :=
  ∀ i k, groupMean i = groupMean k

/-- The phenotype mean within a genotype group. -/
noncomputable def groupPhenotypeMean (n : Fin 3 → ℕ) (Y : (i : Fin 3) → Fin (n i) → ℝ)
    (i : Fin 3) : ℝ :=
  (∑ j, Y i j) / (n i : ℝ)

/-- Levene's deviations use genotype-group phenotype means instead of medians.
Its ANOVA is `groupANOVALoss n Y (groupPhenotypeMean n Y)`. -/
noncomputable def leveneDeviation (n : Fin 3 → ℕ) (Y : (i : Fin 3) → Fin (n i) → ℝ)
    (i : Fin 3) (j : Fin (n i)) : ℝ :=
  absoluteDeviation n Y (groupPhenotypeMean n Y) i j

/-- The pure-interaction phenotype `Y = μ + γ X₁ X₂ + ε`, with no main effects, where
`X₁ ∈ {0, 1, 2}` is the minor-allele count, `X₂` the interaction partner and `ε` additive
noise. -/
def interactionPhenotype {Ω : Type*} (μ γ : ℝ) (X₁ : Ω → Fin 3)
    (X₂ ε : Ω → ℝ) (ω : Ω) : ℝ :=
  μ + γ * (X₁ ω).val * X₂ ω + ε ω

/-- A variance QTL has two positive-probability genotype groups with different
conditional phenotype variances. This criterion mentions no interaction partner. -/
def IsVarianceQTL {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X₁ : Ω → Fin 3) (Y : Ω → ℝ) : Prop :=
  ∃ x x' : Fin 3,
    0 < P (X₁ ⁻¹' {x}) ∧ 0 < P (X₁ ⁻¹' {x'}) ∧
      variance Y (P[|X₁ ⁻¹' {x}]) ≠ variance Y (P[|X₁ ⁻¹' {x'}])

/-- For `Y = μ + γ X₁ X₂ + ε` under a probability measure, with `X₁` measurable, the conditional
mean in genotype group `x` is `μ + γ m x` and its conditional variance is `γ² v₂ x² + v`, where
`m` and `v₂` are the mean and variance of `X₂` and `v` is the variance of `ε`.
The partner and noise are square-integrable and measurable, the noise is centered,
and the partner-noise pair is independent of genotype, with partner and noise independent.
Conditioning is restricted to positive-probability genotype groups.

A nonzero interaction and positive partner variance produce a variance QTL when two
supported genotype counts have different squares. When `m = 0`, every supported group
has mean `μ`, so the variance effect persists without a marginal mean effect.
The variance-QTL criterion can nominate a locus without specifying the partner; this is
the rationale for screening before targeted interaction tests rather than an exhaustive
partner search. This statement does not assert a multiple-testing or power guarantee.

DRM is defined by `IsDRMFit` and `drmNull`; Brown–Forsythe applies genotype ANOVA to the
same median-centered deviations, while Levene centers at `groupPhenotypeMean`.
The reported simulation robustness and BMI/FTO findings are empirical context.

Source: A. R. Marderstein, E. R. Davenport, S. Kulm et al., "Leveraging phenotypic
variability to identify genetic interactions in human phenotypes", American Journal of
Human Genetics (2021), Material and Methods ("Description and implementation of variance
tests") and Results, Figures 1–2, https://doi.org/10.1016/j.ajhg.2020.11.016. -/
public theorem_wanted interaction_conditional_moments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X₁ : Ω → Fin 3) (X₂ ε : Ω → ℝ) (μ γ m v₂ v : ℝ)
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hε : Measurable ε)
    (hX₂L2 : MemLp X₂ 2 P) (hεL2 : MemLp ε 2 P)
    (hpair : IndepFun (fun ω => (X₂ ω, ε ω)) X₁ P)
    (hnoise : IndepFun X₂ ε P)
    (hmean : ∫ ω, X₂ ω ∂P = m) (hcentered : ∫ ω, ε ω ∂P = 0)
    (hpartnerVariance : variance X₂ P = v₂) (hnoiseVariance : variance ε P = v) :
    (∀ x : Fin 3, 0 < P (X₁ ⁻¹' {x}) →
      (∫ ω, interactionPhenotype μ γ X₁ X₂ ε ω ∂(P[|X₁ ⁻¹' {x}])) =
          μ + γ * m * (x.val : ℝ) ∧
        variance (interactionPhenotype μ γ X₁ X₂ ε) (P[|X₁ ⁻¹' {x}]) =
          γ ^ 2 * v₂ * (x.val : ℝ) ^ 2 + v) ∧
    (γ ≠ 0 → 0 < v₂ →
      (∃ x x' : Fin 3, 0 < P (X₁ ⁻¹' {x}) ∧ 0 < P (X₁ ⁻¹' {x'}) ∧
        (x.val : ℝ) ^ 2 ≠ (x'.val : ℝ) ^ 2) →
      IsVarianceQTL P X₁ (interactionPhenotype μ γ X₁ X₂ ε)) ∧
    (m = 0 → ∀ x : Fin 3, 0 < P (X₁ ⁻¹' {x}) →
      (∫ ω, interactionPhenotype μ γ X₁ X₂ ε ω ∂(P[|X₁ ⁻¹' {x}])) = μ)

end WantedExt.Biology.DeviationRegressionModelWanted
