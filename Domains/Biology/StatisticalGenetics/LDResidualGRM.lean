/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.LDScore
public import Domains.Biology.StatisticalGenetics.GREMLREML
import Mathlib.Data.Matrix.Mul

/-!
# LD-residual genetic relationship matrix

The LD residual of a marker is its genotype column with the least-squares fit on its selected
preceding markers removed. The main result is that each residual is orthogonal to every linear
combination of its selected predecessors.

## Main results

* `WantedExt.Biology.LDResidualGRMWanted.windowBp`: the physical window in base pairs.
* `WantedExt.Biology.LDResidualGRMWanted.predecessorMatrix`: the selected predecessor columns.
* `WantedExt.Biology.LDResidualGRMWanted.ldResidual`: the LD residual of a marker.
* `WantedExt.Biology.LDResidualGRMWanted.empiricalVariance`: empirical variance with divisor `N`.
* `WantedExt.Biology.LDResidualGRMWanted.totalResidualVariance`: the sum of empirical residual
  variances.
* `WantedExt.Biology.LDResidualGRMWanted.ldResidual_orthogonal`: each LD residual is orthogonal
  to every linear combination of its selected preceding markers.
* `WantedExt.Biology.LDResidualGRMWanted.ldResidualMatrix`: the matrix whose columns are
  the LD residuals.
* `WantedExt.Biology.LDResidualGRMWanted.ldResidualGRM`: the LD-residual GRM.
* `WantedExt.Biology.LDResidualGRMWanted.ldResidualCov`: the GREML covariance for the
  LD-residual GRM.

## References

* A. Gusev et al., "Quantifying missing heritability at known GWAS loci", PLoS Genetics
  9 (2013), e1003993, Methods sections "Variance-components model" and "Transformation by linear
  regression (LD-residual)", https://doi.org/10.1371/journal.pgen.1003993.
-/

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

/-- The LD residual of marker `j`: `x - B *ᵥ ((Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ x))`, where `x` is column `j` of
`X` and `B = predecessorMatrix X P j` keeps every row of `X` and the columns indexed by `P j`. The
inverse is Mathlib's matrix inverse, which is `0` when `Bᵀ * B` is singular, so the residual is then
`x` itself. -/
noncomputable def ldResidual {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (P : Fin M → Finset (Fin M)) (j : Fin M) : Fin N → ℝ :=
  let B := predecessorMatrix X P j
  let x := fun i => X i j
  x - B *ᵥ ((Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ x))

/-- Empirical variance with divisor `N`: the average squared deviation from the sample mean. -/
noncomputable def empiricalVariance {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  Finset.univ.expect fun i => (v i - Finset.univ.expect v) ^ 2

/-- The sum of empirical residual variances over the selected genome or locus. -/
noncomputable def totalResidualVariance {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (P : Fin M → Finset (Fin M)) : ℝ :=
  ∑ j, empiricalVariance (ldResidual X P j)

/-- The normal-equation residual `x - B *ᵥ ((Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ x))` is orthogonal to every
linear combination `B *ᵥ c` of the columns of `B` when the Gram matrix `Bᵀ * B` has invertible
determinant: applying `Bᵀ *ᵥ` to the residual gives `Bᵀ *ᵥ x - Bᵀ *ᵥ x = 0` by the normal
equations, and `⬝ᵥ` moves `B` across as `Bᵀ`. -/
private theorem residual_orthogonal {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (B : Matrix n p ℝ) (x : n → ℝ) (hG : IsUnit (Bᵀ * B).det) (c : p → ℝ) :
    (x - B *ᵥ ((Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ x))) ⬝ᵥ (B *ᵥ c) = 0 := by
  have hginv : (Bᵀ * B) * (Bᵀ * B)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hG
  have key : Bᵀ *ᵥ (x - B *ᵥ ((Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ x))) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hginv,
      Matrix.one_mulVec, sub_self]
  calc (x - B *ᵥ ((Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ x))) ⬝ᵥ (B *ᵥ c)
      = (Bᵀ *ᵥ (x - B *ᵥ ((Bᵀ * B)⁻¹ *ᵥ (Bᵀ *ᵥ x)))) ⬝ᵥ c := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = (0 : p → ℝ) ⬝ᵥ c := by rw [key]
    _ = 0 := zero_dotProduct c

set_option linter.unusedVariables false in
/-- Each least-squares LD residual is orthogonal to every linear combination of its selected
preceding markers. The genotype columns are standardized using divisor `N`, positions are
nondecreasing in base pairs, and the selected sets lie in the 100 kb genotyped or 500 kb imputed
window. Correlation pruning is represented by its required outcome: every selected Gram matrix
has invertible determinant. The number of individuals `N` is positive, and the sum of the
`N`-normalized empirical variances of the residuals (`totalResidualVariance X P`) is assumed
positive.

Source: A. Gusev et al., "Quantifying missing heritability at known GWAS loci", PLoS Genetics
9 (2013), e1003993, Methods sections "Variance-components model" and "Transformation by linear
regression (LD-residual)", https://doi.org/10.1371/journal.pgen.1003993. -/
public theorem ldResidual_orthogonal (N M : ℕ) (hN : 0 < N)
    (X : Matrix (Fin N) (Fin M) ℝ) (hX : LDScore.IsStandardized X)
    (position : Fin M → ℕ) (hposition : Monotone position) (imputed : Bool)
    (P : Fin M → Finset (Fin M))
    (hP : ∀ j k, k ∈ P j → k < j ∧ position j - position k ≤ windowBp imputed)
    (hGram : ∀ j, IsUnit ((predecessorMatrix X P j)ᵀ * predecessorMatrix X P j).det)
    (hvariance : 0 < totalResidualVariance X P) :
    ∀ (j : Fin M) (c : ↥(P j) → ℝ),
      ldResidual X P j ⬝ᵥ (predecessorMatrix X P j *ᵥ c) = 0 := by
  intro j c
  exact residual_orthogonal (predecessorMatrix X P j) (fun i => X i j) (hGram j) c

/-- The matrix whose columns are the LD residuals. -/
noncomputable def ldResidualMatrix {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (P : Fin M → Finset (Fin M)) : Matrix (Fin N) (Fin M) ℝ :=
  fun i j => ldResidual X P j i

/-- The LD-residual GRM `(totalResidualVariance X P)⁻¹ • (R * Rᵀ)`, where
`R = ldResidualMatrix X P`: the cross-product matrix of the LD residuals divided by the sum of their
empirical variances. It is interpreted when `totalResidualVariance X P > 0`; when that sum is `0`
the inverse is `0` and so is the matrix. -/
noncomputable def ldResidualGRM {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (P : Fin M → Finset (Fin M)) : Matrix (Fin N) (Fin N) ℝ :=
  let R := ldResidualMatrix X P
  (totalResidualVariance X P)⁻¹ • (R * Rᵀ)

/-- The GREML covariance `σ²_g K + σ²_e I` at `θ = (σ²_g, σ²_e)` for the LD-residual GRM
`K = ldResidualGRM X P`, that is `GREMLREML.gremlCov (ldResidualGRM X P) θ`. -/
noncomputable def ldResidualCov {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ)
    (P : Fin M → Finset (Fin M)) (θ : ℝ × ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  GREMLREML.gremlCov (ldResidualGRM X P) θ

end WantedExt.Biology.LDResidualGRMWanted
