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

/-- Least-squares loss summed over the tissues: `∑ i, ‖Y i - X i B·i‖² / (2 * N i)`, the
squared Euclidean residual of tissue `i` divided by twice its sample count `N i`. -/
noncomputable def leastSquaresLoss {M P : ℕ} (N : Fin P → ℕ)
    (X : (i : Fin P) → Matrix (Fin (N i)) (Fin M) ℝ)
    (Y : (i : Fin P) → Fin (N i) → ℝ) (B : Matrix (Fin M) (Fin P) ℝ) : ℝ :=
  ∑ i : Fin P, sqL2norm (Y i - (X i).mulVec (fun j ↦ B j i)) / (2 * (N i : ℝ))

/-- Sparse group-lasso criterion: the least-squares loss plus `lam₁ * ∑ i, ‖B·i‖₁ / N i`
(an ℓ₁ penalty on each tissue's effect column, divided by its sample count) plus
`lam₂ * ∑ j, ‖Bj·‖₂` (a Euclidean penalty on each SNP's effects across the tissues). -/
noncomputable def sparseGroupLassoObjective {M P : ℕ} (N : Fin P → ℕ)
    (X : (i : Fin P) → Matrix (Fin (N i)) (Fin M) ℝ)
    (Y : (i : Fin P) → Fin (N i) → ℝ) (lam₁ lam₂ : ℝ)
    (B : Matrix (Fin M) (Fin P) ℝ) : ℝ :=
  leastSquaresLoss N X Y B +
    lam₁ * (∑ i : Fin P, l1norm (fun j ↦ B j i) / (N i : ℝ)) +
    lam₂ * (∑ j : Fin M, ‖(toLp 2 (B j) : EuclideanSpace ℝ (Fin P))‖)

/-- Expression imputed in tissue `i` from a genotype vector `x` and a SNP-effect matrix `B`:
the dot product `∑ j, x j * B j i` of `x` with the `i`-th column of `B`. -/
noncomputable def imputedExpression {M P : ℕ} (B : Matrix (Fin M) (Fin P) ℝ)
    (x : Fin M → ℝ) (i : Fin P) : ℝ :=
  x ⬝ᵥ (fun j ↦ B j i)

/-- **The sparse group-lasso criterion is convex and attains its minimum.**
For a fixed gene with `M` cis-SNPs and `P` tissues, sample counts `N i > 0` and tuning
parameters `0 ≤ lam₁` and `0 ≤ lam₂`, the criterion
`∑ i, ‖Y i - X i B·i‖² / (2 * N i) + lam₁ * ∑ i, ‖B·i‖₁ / N i + lam₂ * ∑ j, ‖Bj·‖₂`
is convex in the effect matrix `B` and has a global minimizer. The minimizer is unique
whenever the least-squares part is strictly convex in `B`, and full column rank of every
tissue's design matrix, expressed by injectivity of its matrix action, makes that part
strictly convex.

The claims are deterministic: no model, noise distribution or independence assumption is
used, and existence holds for every such criterion, zero tuning parameters and
rank-deficient designs included. Each tissue has its own observed samples, so donor sets
may overlap or be incomplete. In the source, `X i` holds centered genotypes and `Y i`
covariate-adjusted expression under the model `Y i = X i B·i + ε i`.

Source: Y. Hu, M. Li, Q. Lu, H. Weng et al., "A statistical framework for cross-tissue
transcriptome-wide association analysis", Nature Genetics 51 (2019), 568–576,
Online Methods, "Penalized regression model for cross-tissue expression imputation",
https://doi.org/10.1038/s41588-019-0345-7, PMCID PMC6788740. The source defines the
estimator as a minimizer of this criterion; it does not state the convexity, existence,
uniqueness or rank claims. -/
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
