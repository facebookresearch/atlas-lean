/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Profile likelihood of a single causal variant from association z-scores

Let `Z = (z_1, …, z_M)` be association z-scores at `M` SNPs whose pairwise
genotype correlations form a positive definite LD matrix `S` with `S_ii = 1`.
Under the single-causal-variant model with causal SNP `c` and non-centrality
`λ`, `Z ~ N(λ S e_c, S)` where `e_c` is the `c`-th standard basis vector.

The log-likelihood is maximized over `λ` at `λ̂_c = z_c`, and the profile
log-likelihood is
`log L(Z; c, λ̂_c) = 1/2 (-ZᵀS⁻¹Z + z_c²) - 1/2 log((2π)^M|S|)`.
Hence for candidate causal SNPs `i` and `j`, the profile log-likelihood ratio
is `1/2 (z_i² - z_j²)`: candidates are ranked by their marginal χ² statistics.

Sources: S. Chun, A. Casparino, N. A. Patsopoulos et al., "Limited statistical
evidence for shared genetic effects of eQTLs and autoimmune-disease-associated
loci in three major immune-cell types", Nature Genetics (2017), Online Methods,
"Joint likelihood mapping (JLIM)", https://doi.org/10.1038/ng.3795 (PMC5374036).
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.GaussianDensity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace WantedExt.Biology.SingleCausalProfileLikelihoodWanted

open Matrix WithLp MetaMathlibExt

/-- Mean vector `λ S e_c` of the z-scores under the single-causal-variant model
with causal SNP `c` and non-centrality `λ`: the LD matrix `S` applied to the
`c`-th standard basis vector, scaled by `λ`. -/
noncomputable def causalMean {M : ℕ} (S : Matrix (Fin M) (Fin M) ℝ) (c : Fin M)
    (lam : ℝ) : EuclideanSpace ℝ (Fin M) :=
  lam • toEuclideanLin S (EuclideanSpace.single c 1)

/-- Log-likelihood `log L(Z; c, λ)` of the z-scores `Z` under the
single-causal-variant model with causal SNP `c` and non-centrality `λ`: the log
of the multivariate normal density with mean `causalMean S c lam` and covariance
`S`, reusing `multivariateGaussianPDFReal`. -/
noncomputable def causalLogLik {M : ℕ} (S : Matrix (Fin M) (Fin M) ℝ)
    (Z : EuclideanSpace ℝ (Fin M)) (c : Fin M) (lam : ℝ) : ℝ :=
  Real.log (multivariateGaussianPDFReal (causalMean S c lam) S Z)

/-- **Profile likelihood of a single causal variant** (Chun et al. 2017, JLIM).
For z-scores `Z` at `M` SNPs with positive definite LD matrix `S` (`S_ii = 1`),
the log-likelihood with causal SNP `c` is maximized over the non-centrality `λ`
at `λ̂_c = z_c`; the profile log-likelihood is
`1/2 (-ZᵀS⁻¹Z + z_c²) - 1/2 log((2π)^M|S|)`; and for candidates `i, j` the
profile log-likelihood ratio is `1/2 (z_i² - z_j²)`, so candidates are ranked by
their marginal χ² statistics. `Fin M` is finite, and `c : Fin M` forces `M > 0`.

Source: Chun et al., Nature Genetics (2017), Online Methods, "Joint likelihood
mapping (JLIM)", https://doi.org/10.1038/ng.3795. -/
public theorem_wanted causalLogLik_profile {M : ℕ} (S : Matrix (Fin M) (Fin M) ℝ)
    (hS : S.PosDef) (hdiag : ∀ i, S i i = 1) (Z : EuclideanSpace ℝ (Fin M))
    (c : Fin M) :
    (∀ lam : ℝ, causalLogLik S Z c lam ≤ causalLogLik S Z c (Z c)) ∧
      (causalLogLik S Z c (Z c) =
        1 / 2 * (-(ofLp Z ⬝ᵥ S⁻¹ *ᵥ ofLp Z) + (Z c) ^ 2) -
          1 / 2 * Real.log ((2 * Real.pi) ^ M * |S.det|)) ∧
      ∀ i j : Fin M, causalLogLik S Z i (Z i) - causalLogLik S Z j (Z j) =
        1 / 2 * ((Z i) ^ 2 - (Z j) ^ 2)

end WantedExt.Biology.SingleCausalProfileLikelihoodWanted
