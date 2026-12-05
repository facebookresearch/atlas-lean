/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.GLM.Canonical
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.TractorRegressionWanted

open scoped BigOperators

open MathlibExt.Probability.Statistics.GLM

/-- Intercept, local-ancestry dosages, ancestry-specific allele counts, and covariates.
`none` indexes ancestry `0`; `some j` indexes additional ancestry `j + 2`.
Ancestry `1` is the reference ancestry for local-ancestry dosage. -/
abbrev FullColumn (extra covariates : ℕ) :=
  Unit ⊕ (Option (Fin extra) ⊕ (Fin (extra + 2) ⊕ Fin covariates))

/-- The nuisance columns retained when all ancestry-specific allele effects are zero. -/
abbrev NullColumn (extra covariates : ℕ) :=
  Unit ⊕ (Option (Fin extra) ⊕ Fin covariates)

/-- The ancestry represented by a local-ancestry column, omitting reference ancestry `1`. -/
def dosageAncestry (extra : ℕ) : Option (Fin extra) → Fin (extra + 2)
  | none => 0
  | some j => ⟨j.val + 2, Nat.add_lt_add_right j.isLt 2⟩

/-- Number of the individual's two phased haplotypes assigned to ancestry `r`. -/
def ancestryDosage {n extra : ℕ} (ancestry : Fin n → Fin 2 → Fin (extra + 2))
    (i : Fin n) (r : Fin (extra + 2)) : ℕ :=
  (Finset.univ.filter fun h => ancestry i h = r).card

/-- Risk-allele copies on the phased haplotypes assigned to ancestry `r`. -/
def ancestryAlleleCount {n extra : ℕ} (ancestry : Fin n → Fin 2 → Fin (extra + 2))
    (risk : Fin n → Fin 2 → Bool) (i : Fin n) (r : Fin (extra + 2)) : ℕ :=
  (Finset.univ.filter fun h => ancestry i h = r ∧ risk i h = true).card

/-- Ordinary diploid genotype allele count at the SNP. -/
def genotypeAlleleCount {n : ℕ} (risk : Fin n → Fin 2 → Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun h => risk i h = true).card

/-- Tractor design derived from phased ancestry calls, risk alleles, and fixed covariates. -/
def tractorDesign {n extra covariates : ℕ}
    (ancestry : Fin n → Fin 2 → Fin (extra + 2)) (risk : Fin n → Fin 2 → Bool)
    (x : Fin n → Fin covariates → ℝ) : Matrix (Fin n) (FullColumn extra covariates) ℝ :=
  fun i column => match column with
    | .inl _ => 1
    | .inr (.inl j) => ancestryDosage ancestry i (dosageAncestry extra j)
    | .inr (.inr (.inl r)) => ancestryAlleleCount ancestry risk i r
    | .inr (.inr (.inr j)) => x i j

/-- Embed the null model by retaining nuisance coefficients and setting every allele effect
to zero. In the two-ancestry case these are exactly the two removed coefficients. -/
def nullCoefficients {extra covariates : ℕ} (γ : NullColumn extra covariates → ℝ) :
    FullColumn extra covariates → ℝ
  | .inl u => γ (.inl u)
  | .inr (.inl j) => γ (.inr (.inl j))
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr j)) => γ (.inr (.inr j))

/-- A regression model specified by its phased SNP data. All coefficients range freely over
the full column space. Binary responses are conditionally independent Bernoulli observations
given this fixed design; continuous responses have the specified conditional mean and are fit
by least squares. The removed parameter count is nominal, without a calibration assertion. -/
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
in the two-ancestry formula covariate `j` corresponds to the page's `X_{j+4,i}`.

Source: E. G. Atkinson et al., "Tractor uses local ancestry to enable the inclusion of admixed
individuals in GWAS and to boost power", Nature Genetics 53 (2021), 195–204, introductory model
and Methods, "GWAS power simulations incorporating local ancestry".
https://doi.org/10.1038/s41588-020-00766-y -/
public def_wanted tractorRegression (n extra covariates : ℕ)
    (ancestry : Fin n → Fin 2 → Fin (extra + 2)) (risk : Fin n → Fin 2 → Bool)
    (x : Fin n → Fin covariates → ℝ) :
    TractorRegressionModel n extra covariates ancestry risk x

end WantedExt.Biology.TractorRegressionWanted
