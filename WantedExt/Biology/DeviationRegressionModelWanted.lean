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
public import Domains.Biology.DeviationRegressionModel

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

end WantedExt.Biology.DeviationRegressionModelWanted
