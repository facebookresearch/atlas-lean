/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.HighDimensional.LassoBasicInequality
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Sparse group-lasso cross-tissue expression imputation -/

@[expose] public section

namespace WantedExt.Biology.SparseGroupLassoExpressionImputationWanted

open Matrix WithLp MathlibExt.Probability.Statistics.HighDimensional

/-- Tissue-specific least-squares loss, weighted by the positive sample counts. -/
noncomputable def leastSquaresLoss {M P : ℕ} (N : Fin P → ℕ)
    (X : (i : Fin P) → Matrix (Fin (N i)) (Fin M) ℝ)
    (Y : (i : Fin P) → Fin (N i) → ℝ) (B : Matrix (Fin M) (Fin P) ℝ) : ℝ :=
  ∑ i : Fin P, sqL2norm (Y i - (X i).mulVec (fun j ↦ B j i)) / (2 * (N i : ℝ))

/-- Sparse group-lasso criterion with tissue-weighted column ℓ₁ penalties and Euclidean
row penalties across tissues. -/
noncomputable def sparseGroupLassoObjective {M P : ℕ} (N : Fin P → ℕ)
    (X : (i : Fin P) → Matrix (Fin (N i)) (Fin M) ℝ)
    (Y : (i : Fin P) → Fin (N i) → ℝ) (lam₁ lam₂ : ℝ)
    (B : Matrix (Fin M) (Fin P) ℝ) : ℝ :=
  leastSquaresLoss N X Y B +
    lam₁ * (∑ i : Fin P, l1norm (fun j ↦ B j i) / (N i : ℝ)) +
    lam₂ * (∑ j : Fin M, ‖(toLp 2 (B j) : EuclideanSpace ℝ (Fin P))‖)

/-- Expression imputed in tissue `i` from a new genotype vector and fitted SNP effects. -/
noncomputable def imputedExpression {M P : ℕ} (B : Matrix (Fin M) (Fin P) ℝ)
    (x : Fin M → ℝ) (i : Fin P) : ℝ :=
  x ⬝ᵥ (fun j ↦ B j i)

/-- For a fixed gene with finitely many cis-SNPs and tissues, the sparse group-lasso
objective is convex and attains a global minimum for nonnegative tuning parameters.
The minimum is unique if the least-squares loss is strictly convex; full column rank
of every tissue's design matrix, expressed by injectivity of its matrix action,
suffices for that strict convexity. New-genotype expression is the dot product with
the fitted effect column.

`N i > 0` is required for each sampled tissue. `X i` contains centered genotypes and
`Y i` covariate-adjusted expression in the model `Y i = X i B·i + ε i`. Each tissue
has its own observed sample indices, allowing overlapping and incomplete donor sets.
The optimization claims are deterministic: no noise distribution or independence
assumption is needed. Existence is asserted for this particular objective, including
zero tuning parameters and rank-deficient designs.

Source: Y. Hu, M. Li, Q. Lu, H. Weng et al., "A statistical framework for cross-tissue
transcriptome-wide association analysis", Nature Genetics 51 (2019), 568–576,
Online Methods, "Penalized regression model for cross-tissue expression imputation",
https://doi.org/10.1038/s41588-019-0345-7, PMCID PMC6788740. -/
public theorem_wanted sparseGroupLassoExpressionImputation {M P : ℕ}
    (N : Fin P → ℕ) (hN : ∀ i, 0 < N i)
    (X : (i : Fin P) → Matrix (Fin (N i)) (Fin M) ℝ)
    (Y : (i : Fin P) → Fin (N i) → ℝ)
    (lam₁ lam₂ : ℝ) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) :
    let F := sparseGroupLassoObjective N X Y lam₁ lam₂
    ConvexOn ℝ Set.univ F ∧
      (∃ Bhat : Matrix (Fin M) (Fin P) ℝ, IsMinOn F Set.univ Bhat) ∧
      (StrictConvexOn ℝ Set.univ (leastSquaresLoss N X Y) →
        ∃! Bhat : Matrix (Fin M) (Fin P) ℝ, IsMinOn F Set.univ Bhat) ∧
      ((∀ i, Function.Injective (X i).mulVec) →
        StrictConvexOn ℝ Set.univ (leastSquaresLoss N X Y))

end WantedExt.Biology.SparseGroupLassoExpressionImputationWanted
