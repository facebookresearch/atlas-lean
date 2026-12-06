/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Identifiability of a hierarchical methylation mixture

The integrated model has independent Gaussian observations whose phenotype effects are
multiplied by cell proportions. Identifiability is stated on the parameter space with fixed,
labelled anchor sites and nondegenerate observed Gaussian densities.
-/

@[expose] public section

open scoped BigOperators NNReal

namespace WantedExt.Biology.HierarchicalMethylationIdentifiabilityWanted

/-- The five parameter families, for `n` samples, `m` CpG sites, `K` cell types and `q`
phenotypes. Variance parameters are variances, rather than signed standard deviations. -/
public structure Parameters (n m K q : ℕ) where
  /-- Cell proportions, with cell types as rows and samples as columns. -/
  composition : Matrix (Fin K) (Fin n) ℝ
  /-- Baseline methylation by site and cell type. -/
  baseline : Fin m → Fin K → ℝ
  /-- Cell-type-specific phenotype effects. -/
  effect : Fin m → Fin K → Fin q → ℝ
  /-- Cell-type-specific methylation variances. -/
  cellVariance : Fin m → Fin K → ℝ≥0
  /-- Observation-noise variances. -/
  noiseVariance : Fin m → ℝ≥0

/-- Mean after integrating out the cell-type-specific methylation levels, for fixed
sample-by-phenotype covariates `x`. -/
public noncomputable def observedMean {n m K q : ℕ} (θ : Parameters n m K q)
    (x : Fin n → Fin q → ℝ) (i : Fin n) (j : Fin m) : ℝ :=
  (∑ k, θ.composition k i * θ.baseline j k) +
    ∑ ℓ, x i ℓ * ∑ k, θ.composition k i * θ.effect j k ℓ

/-- Variance of the independent weighted cell-type levels plus observation noise. -/
public noncomputable def observedVariance {n m K q : ℕ} (θ : Parameters n m K q)
    (i : Fin n) (j : Fin m) : ℝ≥0 :=
  θ.noiseVariance j +
    ∑ k, θ.cellVariance j k * ⟨θ.composition k i ^ 2, sq_nonneg _⟩

/-- Product of the marginal normal densities over every sample and CpG site. -/
public noncomputable def likelihood {n m K q : ℕ} (θ : Parameters n m K q)
    (x : Fin n → Fin q → ℝ) (O : Fin m → Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j, ProbabilityTheory.gaussianPDFReal
    (observedMean θ x i j) (observedVariance θ i j) (O j i)

/-- Concatenated baseline and phenotype-weighted composition blocks: `none` indexes the
baseline block and `some ℓ` the phenotype block `ℓ`. Rows are samples. -/
public def meanDesign {n K q : ℕ} (P : Matrix (Fin K) (Fin n) ℝ)
    (x : Fin n → Fin q → ℝ) : Matrix (Fin n) (Option (Fin q) × Fin K) ℝ :=
  fun i c => match c.1 with
    | none => P c.2 i
    | some ℓ => x i ℓ * P c.2 i

/-- Squared-composition design, with the noise column of ones indexed by `none`. -/
public def varianceDesign {n K : ℕ} (P : Matrix (Fin K) (Fin n) ℝ) :
    Matrix (Fin n) (Option (Fin K)) ℝ :=
  fun i c => match c with
    | none => 1
    | some k => P k i ^ 2

/-- **Identifiability of the hierarchical cell-type mixture model for methylation.**
For fixed covariates, equality of the integrated likelihoods for every observation array
identifies all compositions, baselines, phenotype effects, cell variances and noise variances,
provided the mean and variance designs have full column rank and each cell type has an anchor
CpG with its coordinate baseline and no phenotype effects.

The anchor sites `r` are fixed and labelled in the parameter space: both parameter sets obey
the same anchor restrictions. This makes explicit the anchor interpretation used to recover
labelled compositions, rather than identifying them only up to a cell-type permutation.
The observed variances are strictly positive in both parameter sets, making the normal
likelihood a product of probability densities. Individual variance components may be zero.
Finite samples, sites, cell types and phenotypes are indexed by `Fin`; nonempty cell types
are explicit. No further sample-size bounds are imposed beyond the two rank assumptions.

Source: X. Luo, C. Yang and Y. Wei, "Detection of cell-type-specific risk-CpG sites in
epigenome-wide association studies", Nature Communications 10 (2019), 3113, Methods,
Eqs. (3)–(4), model likelihood, Theorem 1 and its proof,
https://doi.org/10.1038/s41467-019-10864-z. -/
public theorem_wanted identifiable {n m K q : ℕ} (hK : 0 < K)
    (x : Fin n → Fin q → ℝ) (r : Fin K → Fin m)
    (θ θ' : Parameters n m K q)
    (hComposition : ∀ k i, 0 ≤ θ.composition k i)
    (hComposition' : ∀ k i, 0 ≤ θ'.composition k i)
    (hSimplex : ∀ i, ∑ k, θ.composition k i = 1)
    (hSimplex' : ∀ i, ∑ k, θ'.composition k i = 1)
    (hVariance : ∀ i j, 0 < observedVariance θ i j)
    (hVariance' : ∀ i j, 0 < observedVariance θ' i j)
    (hAnchorBaseline : ∀ k k', θ.baseline (r k) k' = if k' = k then 1 else 0)
    (hAnchorBaseline' : ∀ k k', θ'.baseline (r k) k' = if k' = k then 1 else 0)
    (hAnchorEffect : ∀ k k' ℓ, θ.effect (r k) k' ℓ = 0)
    (hAnchorEffect' : ∀ k k' ℓ, θ'.effect (r k) k' ℓ = 0)
    (hMeanRank : (meanDesign θ.composition x).rank = (q + 1) * K)
    (hVarianceRank : (varianceDesign θ.composition).rank = K + 1)
    (hLikelihood : ∀ O : Fin m → Fin n → ℝ, likelihood θ x O = likelihood θ' x O) :
    θ = θ'

end WantedExt.Biology.HierarchicalMethylationIdentifiabilityWanted
