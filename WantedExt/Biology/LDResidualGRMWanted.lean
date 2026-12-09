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
public import Domains.Biology.LDResidualGRM

/-! # LD-residual genetic relationship matrix -/

@[expose] public section

namespace WantedExt.Biology.LDResidualGRMWanted

open Matrix MathlibExt.Biology.StatisticalGenetics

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
