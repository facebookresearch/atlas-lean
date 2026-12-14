/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.GLM.Canonical
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum

/-!
# Tractor local ancestry regression

For `n` individuals with two phased haplotypes each at a biallelic SNP, an ancestry call
`ancestry i h` among `extra + 2` ancestries and a risk-allele indicator `risk i h` for each
haplotype `h`, and covariates `x i j`, `tractorDesign` is the design matrix with an intercept
column, a local-ancestry dosage column for ancestry `0` and for each additional ancestry `j + 2`,
an ancestry-specific allele-count column for every ancestry, and the covariate columns.
`tractorRegression` builds the `TractorRegressionModel` of these data: the success probabilities
$\sigma(\eta_i)$, with $\sigma$ the logistic function and $\eta = X \beta$ the linear predictor of
the design $X$ and coefficients $\beta$, which lie strictly between $0$ and $1$ and have log odds
$\eta_i$; the null predictor, in which every allele-count coefficient is zero; the
continuous-phenotype mean $\eta_i$ and, for phenotypes $y$, the least-squares objective
$\sum_i (y_i - \eta_i)^2$; the likelihood-ratio statistic, twice the supremum of the logistic log
likelihood over all coefficients minus its supremum over the null coefficients; the count
`extra + 2` of removed parameters; and the facts that each ancestry dosage is at most $2$, that
each ancestry's allele count is at most its dosage, and that the allele counts sum to the genotype
count.

## Implementation notes

The allele counts sum to the genotype count by splitting the risk-carrying haplotypes according
to their ancestry, and the log odds follow from $\sigma(t) e^{-t} = \sigma(-t) = 1 - \sigma(t)$
for real $t$.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.TractorRegressionWanted

open scoped BigOperators

open MathlibExt.Probability.Statistics.GLM

/-- The columns of the Tractor design: the intercept, the local-ancestry dosage columns of ancestry
`0` and of each additional ancestry `j + 2` (ancestry `1` is the dosage reference and has no
column), one ancestry-specific allele-count column for each ancestry, and the covariates. Of the
dosage columns, `none` is that of ancestry `0` and `some j` that of ancestry `j + 2`. Atkinson et
al. (2021) state the two-way model logit[Y] = b0 + b1X1 + b2X2 + b3X3 + … + bkXk, with "X4–Xk ...
other covariates, such as age, sex, the estimate of global ancestry", and remark that the model "is
designed for a two-way admixed scenario but can be readily scaled to an arbitrary number of
ancestries with the addition of terms". -/
abbrev FullColumn (extra covariates : ℕ) :=
  Unit ⊕ (Option (Fin extra) ⊕ (Fin (extra + 2) ⊕ Fin covariates))

/-- The columns of the null model: the intercept, the local-ancestry dosage columns and the
covariates, without the allele-count columns. Atkinson et al. (2021): "The significance of the risk
allele is evaluated with a likelihood ratio test comparing the full model with a model fit without
the risk allele". -/
abbrev NullColumn (extra covariates : ℕ) :=
  Unit ⊕ (Option (Fin extra) ⊕ Fin covariates)

/-- The ancestry of a local-ancestry dosage column: ancestry `0` for the first dosage column
(`none`) and ancestry `j + 2` for the column of additional ancestry `j + 2` (`some j`). Reference
ancestry `1` has no dosage column. In the source's two-way model the one dosage column is X1;
Atkinson et al. (2021): "X1 is the number of haplotypes of the index ancestry present at that locus
for each individual". -/
def dosageAncestry (extra : ℕ) : Option (Fin extra) → Fin (extra + 2)
  | none => 0
  | some j => ⟨j.val + 2, Nat.add_lt_add_right j.isLt 2⟩

/-- Number of the individual's two phased haplotypes assigned to ancestry `r`. Atkinson et al.
(2021): "X1 is the number of haplotypes of the index ancestry present at that locus for each
individual". -/
def ancestryDosage {n extra : ℕ} (ancestry : Fin n → Fin 2 → Fin (extra + 2))
    (i : Fin n) (r : Fin (extra + 2)) : ℕ :=
  (Finset.univ.filter fun h => ancestry i h = r).card

/-- Number of the individual's phased haplotypes assigned to ancestry `r` that carry the risk
allele. Atkinson et al. (2021): "X2 is the number of copies of the risk allele coming from the first
ancestry, X3 is the number of copies coming from the second ancestry". -/
def ancestryAlleleCount {n extra : ℕ} (ancestry : Fin n → Fin 2 → Fin (extra + 2))
    (risk : Fin n → Fin 2 → Bool) (i : Fin n) (r : Fin (extra + 2)) : ℕ :=
  (Finset.univ.filter fun h => ancestry i h = r ∧ risk i h = true).card

/-- Risk-allele count at the SNP: the number of the individual's two haplotypes that carry the risk
allele. -/
def genotypeAlleleCount {n : ℕ} (risk : Fin n → Fin 2 → Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun h => risk i h = true).card

/-- The Tractor design matrix, with one row per individual `i`. Its entries are `1` in the intercept
column; in the dosage column of ancestry `0`, or of additional ancestry `j + 2`, the number of the
individual's haplotypes assigned to that ancestry; in the allele-count column of ancestry `r`, the
number of haplotypes assigned to `r` that carry the risk allele; and in covariate column `j`, the
covariate `x i j`. In the source's two-way model these are the columns 1, X1, X2, X3 and the
covariates X4–Xk of logit[Y] = b0 + b1X1 + b2X2 + b3X3 + … + bkXk (Atkinson et al. (2021)). -/
def tractorDesign {n extra covariates : ℕ}
    (ancestry : Fin n → Fin 2 → Fin (extra + 2)) (risk : Fin n → Fin 2 → Bool)
    (x : Fin n → Fin covariates → ℝ) : Matrix (Fin n) (FullColumn extra covariates) ℝ :=
  fun i column => match column with
    | .inl _ => 1
    | .inr (.inl j) => ancestryDosage ancestry i (dosageAncestry extra j)
    | .inr (.inr (.inl r)) => ancestryAlleleCount ancestry risk i r
    | .inr (.inr (.inr j)) => x i j

/-- Embed the null model: keep the intercept, dosage and covariate coefficients and set every
allele-count coefficient to zero. In the two-ancestry case the zeroed coefficients are b2 and b3,
the two removed by the source's "(two-degrees-of-freedom) model" test. Atkinson et al. (2021): "The
significance of the risk allele is evaluated with a likelihood ratio test comparing the full model
with a model fit without the risk allele". -/
def nullCoefficients {extra covariates : ℕ} (γ : NullColumn extra covariates → ℝ) :
    FullColumn extra covariates → ℝ
  | .inl u => γ (.inl u)
  | .inr (.inl j) => γ (.inr (.inl j))
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr j)) => γ (.inr (.inr j))

/-- The Tractor regression model of phased data at a biallelic SNP, with linear predictor `η = X β`
for the Tractor design `X` and a coefficient vector `β` over all its columns. For a binary phenotype
the success probability of individual `i` is `σ(η i)`, so its log odds equal `η i`, and the outcomes
are conditionally independent Bernoulli observations given the design. For a continuous phenotype
the conditional mean is `η i` and the fit minimizes `∑ i, (y i - η i) ^ 2`. The likelihood-ratio
statistic is twice the supremum over all coefficients of the Bernoulli log likelihood minus its
supremum over the null coefficients, which set every allele-count coefficient to zero; the test
removes `extra + 2` parameters. Each ancestry dosage is at most `2`, each ancestry's allele count is
at most its dosage, and the allele counts sum to the genotype count. Atkinson et al. (2021) state
the two-way model, whose association test compares "the full model with a model fit without the risk
allele", the "(two-degrees-of-freedom) model". -/
structure TractorRegressionModel (n extra covariates : ℕ)
    (ancestry : Fin n → Fin 2 → Fin (extra + 2)) (risk : Fin n → Fin 2 → Bool)
    (x : Fin n → Fin covariates → ℝ) where
  /-- Conditional probability of binary outcome `1`. -/
  successProbability : (FullColumn extra covariates → ℝ) → Fin n → ℝ
  /-- Conditional mean for a continuous phenotype. -/
  continuousMean : (FullColumn extra covariates → ℝ) → Fin n → ℝ
  /-- Least-squares objective for the continuous phenotype. -/
  squaredError : (Fin n → ℝ) → (FullColumn extra covariates → ℝ) → ℝ
  /-- Twice the difference of the full and null supremum log likelihoods. -/
  likelihoodRatio : (Fin n → Fin 2) → ℝ
  /-- Number of ancestry-specific allele coefficients removed in the SNP test. -/
  removedParameterCount : ℕ
  dosage_le_two : ∀ i r, ancestryDosage ancestry i r ≤ 2
  alleleCount_le_dosage : ∀ i r,
    ancestryAlleleCount ancestry risk i r ≤ ancestryDosage ancestry i r
  alleleCount_sum : ∀ i,
    ∑ r, ancestryAlleleCount ancestry risk i r = genotypeAlleleCount risk i
  successProbability_eq : ∀ β i,
    successProbability β i = Real.sigmoid (glmPredictor (tractorDesign ancestry risk x) 0 β i)
  successProbability_bounds : ∀ β i,
    0 < successProbability β i ∧ successProbability β i < 1
  logit_eq : ∀ β i,
    Real.log (successProbability β i / (1 - successProbability β i)) =
      glmPredictor (tractorDesign ancestry risk x) 0 β i
  nullPredictor_eq : ∀ γ i,
    glmPredictor (tractorDesign ancestry risk x) 0 (nullCoefficients γ) i =
      γ (.inl ()) +
        (∑ j, γ (.inr (.inl j)) * ancestryDosage ancestry i (dosageAncestry extra j)) +
        ∑ j, γ (.inr (.inr j)) * x i j
  continuousMean_eq : ∀ β i,
    continuousMean β i = glmPredictor (tractorDesign ancestry risk x) 0 β i
  squaredError_eq : ∀ y β, squaredError y β = ∑ i, (y i - continuousMean β i) ^ 2
  likelihoodRatio_eq : ∀ y,
    likelihoodRatio y = 2 *
      ((⨆ β : FullColumn extra covariates → ℝ,
          logisticLogLik (tractorDesign ancestry risk x) 0 (fun i => (y i).val) β) -
        ⨆ γ : NullColumn extra covariates → ℝ,
          logisticLogLik (tractorDesign ancestry risk x) 0 (fun i => (y i).val)
            (nullCoefficients γ))
  removedParameterCount_eq : removedParameterCount = extra + 2

/-- **Tractor local ancestry regression.** Construct the model specified by the two phased
haplotypes of each individual at a biallelic SNP. With `extra = 0`, ancestry `0` is the index
(first) ancestry and ancestry `1` is the second ancestry. The design columns are the intercept,
`X₁ᵢ = ancestryDosage ancestry i 0`, `X₂ᵢ = ancestryAlleleCount ancestry risk i 0`,
`X₃ᵢ = ancestryAlleleCount ancestry risk i 1`, and the covariates `x i j`.
Thus `X₁ᵢ ∈ {0, 1, 2}` and `X₂ᵢ + X₃ᵢ` is the ordinary genotype allele count.

For binary outcomes the log odds equal
`b₀ + b₁ X₁ᵢ + b₂ X₂ᵢ + b₃ X₃ᵢ + ∑ⱼ b_{j+4} x i j`.
The two allele coefficients are free coordinates, with no equality restriction. Association
compares this full model with the null setting both allele effects to zero while retaining
intercept, local ancestry, and covariates. Its likelihood-ratio statistic uses suprema, because
finite logistic maximum-likelihood estimates need not exist. Binary outcomes take values in
`Fin 2`, and the finite-sample likelihood is the conditionally independent Bernoulli likelihood.
The reported two degrees of freedom count the two removed parameters; no asymptotic chi-square
calibration, identifiability, or attainment of a maximum is asserted.

Continuous outcomes use the same predictor as their conditional mean and the least-squares
objective. Each additional ancestry `j + 2` contributes one dosage column and one allele-count
column, with ancestry `1` retained as the dosage reference. Covariates are indexed from zero here;
in the two-ancestry formula covariate `j` corresponds to the page's `X_{j+4,i}`. Taking ancestry `0`
as the index ancestry loses no generality: replacing X1 by 2 - X1 is absorbed by the intercept, and
relabelling the two ancestries only renames b2 and b3, so neither the model nor the likelihood-ratio
statistic changes.

Source: E. G. Atkinson et al., "Tractor uses local ancestry to enable the inclusion of admixed
individuals in GWAS and to boost power", Nature Genetics 53 (2021), 195–204, introductory model
and Methods, "GWAS power simulations incorporating local ancestry".
https://doi.org/10.1038/s41588-020-00766-y -/
public noncomputable def tractorRegression (n extra covariates : ℕ)
    (ancestry : Fin n → Fin 2 → Fin (extra + 2)) (risk : Fin n → Fin 2 → Bool)
    (x : Fin n → Fin covariates → ℝ) :
    TractorRegressionModel n extra covariates ancestry risk x where
  successProbability β i := Real.sigmoid (glmPredictor (tractorDesign ancestry risk x) 0 β i)
  continuousMean β i := glmPredictor (tractorDesign ancestry risk x) 0 β i
  squaredError y β := ∑ i, (y i - glmPredictor (tractorDesign ancestry risk x) 0 β i) ^ 2
  likelihoodRatio y := 2 *
    ((⨆ β : FullColumn extra covariates → ℝ,
        logisticLogLik (tractorDesign ancestry risk x) 0 (fun i => (y i).val) β) -
      ⨆ γ : NullColumn extra covariates → ℝ,
        logisticLogLik (tractorDesign ancestry risk x) 0 (fun i => (y i).val)
          (nullCoefficients γ))
  removedParameterCount := extra + 2
  dosage_le_two i r := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
  alleleCount_le_dosage i r := Finset.card_le_card fun h hh => by
    simp only [Finset.mem_filter] at hh ⊢
    exact ⟨hh.1, hh.2.1⟩
  alleleCount_sum i := by
    unfold ancestryAlleleCount genotypeAlleleCount
    rw [Finset.card_eq_sum_card_fiberwise (f := ancestry i) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.filter_filter]
    congr 1
    ext h
    simp [and_comm]
  successProbability_eq β i := rfl
  successProbability_bounds β i := ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
  logit_eq β i := by
    set t := glmPredictor (tractorDesign ancestry risk x) 0 β i
    have h : Real.sigmoid t * Real.exp (-t) = 1 - Real.sigmoid t :=
      (Real.sigmoid_mul_rexp_neg t).trans (Real.sigmoid_neg t)
    change Real.log (Real.sigmoid t / (1 - Real.sigmoid t)) = t
    rw [← h, div_mul_eq_div_div, div_self (Real.sigmoid_pos t).ne', one_div, ← Real.exp_neg,
      neg_neg, Real.log_exp]
  nullPredictor_eq γ i := by
    simp [glmPredictor, Matrix.mulVec, dotProduct, tractorDesign, nullCoefficients,
      Fintype.sum_sum_type, mul_comm]
    ring
  continuousMean_eq β i := rfl
  squaredError_eq y β := rfl
  likelihoodRatio_eq y := rfl
  removedParameterCount_eq := rfl

end WantedExt.Biology.TractorRegressionWanted
