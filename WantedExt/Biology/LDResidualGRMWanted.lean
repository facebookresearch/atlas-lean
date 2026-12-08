/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.GREMLREML
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # LD-residual genetic relationship matrix -/

@[expose] public section

namespace WantedExt.Biology.LDResidualGRMWanted

open Matrix MathlibExt.Biology.StatisticalGenetics

/-- Physical window in base pairs: 100 kb for genotyped data, 500 kb for imputed data. -/
def windowBp (imputed : Bool) : ℕ :=
  if imputed then 500000 else 100000

/-- The selected predecessor columns, indexed only by members of `P j`. -/
def predecessorMatrix {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (P : Fin M → Finset (Fin M)) (j : Fin M) : Matrix (Fin N) ↥(P j) ℝ :=
  X.submatrix id Subtype.val

/-- The least-squares LD residual of marker `j`. -/
noncomputable def ldResidual {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (P : Fin M → Finset (Fin M)) (j : Fin M) : Fin N → ℝ :=
  let B := predecessorMatrix X P j
  let x := fun i => X i j
  x - B *ᵥ ((Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ x))

/-- The matrix whose columns are the LD residuals. -/
noncomputable def ldResidualMatrix {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (P : Fin M → Finset (Fin M)) : Matrix (Fin N) (Fin M) ℝ :=
  fun i j => ldResidual X P j i

/-- Empirical variance with divisor `N`: the average squared deviation from the sample mean. -/
noncomputable def empiricalVariance {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  Finset.univ.expect fun i => (v i - Finset.univ.expect v) ^ 2

/-- The sum of empirical residual variances over the selected genome or locus. -/
noncomputable def totalResidualVariance {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (P : Fin M → Finset (Fin M)) : ℝ :=
  ∑ j, empiricalVariance (ldResidual X P j)

/-- The LD-residual GRM, interpreted when `totalResidualVariance X P > 0`. -/
noncomputable def ldResidualGRM {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (P : Fin M → Finset (Fin M)) : Matrix (Fin N) (Fin N) ℝ :=
  let R := ldResidualMatrix X P
  (totalResidualVariance X P)⁻¹ • (R * Rᵀ)

/-- The variance-component covariance at `θ = (σ²_g, σ²_e)`, using the GREML definition. -/
noncomputable def ldResidualCov {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (P : Fin M → Finset (Fin M)) (θ : ℝ × ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  GREMLREML.gremlCov (ldResidualGRM X P) θ

/-- Each least-squares LD residual is orthogonal to every linear combination of its selected
preceding markers. The genotype columns are standardized using divisor `N`, positions are
nondecreasing in base pairs, and the selected sets lie in the 100 kb genotyped or 500 kb imputed
window. Correlation pruning is represented by its required outcome: every selected Gram matrix
has invertible determinant. The residual GRM uses the sum of `N`-normalized empirical residual
variances, assumed positive; the same construction applies to genome-wide or locus-specific
marker lists.

The REML heritability procedure is methodological context: in `y = Zγ + g + e`, the genetic and
environmental covariances are `σ²_g • ldResidualGRM X P` and `σ²_e • 1`, with their sum given by
`ldResidualCov`. For nonnegative variance components with positive sum, the heritability ratio
is `σ²_g / (σ²_g + σ²_e)`.

Source: A. Gusev et al., "Quantifying missing heritability at known GWAS loci", PLoS Genetics
9 (2013), e1003993, Methods sections "Variance-components model" and "Transformation by linear
regression (LD-residual)", https://doi.org/10.1371/journal.pgen.1003993. -/
public theorem_wanted ldResidual_orthogonal (N M : ℕ) (hN : 0 < N)
    (X : Matrix (Fin N) (Fin M) ℝ) (hX : LDScore.IsStandardized X)
    (position : Fin M → ℕ) (hposition : Monotone position) (imputed : Bool)
    (P : Fin M → Finset (Fin M))
    (hP : ∀ j k, k ∈ P j → k < j ∧ position j - position k ≤ windowBp imputed)
    (hGram : ∀ j, IsUnit ((predecessorMatrix X P j)ᵀ * predecessorMatrix X P j).det)
    (hvariance : 0 < totalResidualVariance X P) :
    ∀ (j : Fin M) (c : ↥(P j) → ℝ),
      ldResidual X P j ⬝ᵥ (predecessorMatrix X P j *ᵥ c) = 0

end WantedExt.Biology.LDResidualGRMWanted
