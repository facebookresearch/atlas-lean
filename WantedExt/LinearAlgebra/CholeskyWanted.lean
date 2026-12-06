/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Block
public import MathlibExt.LinearAlgebra.Matrix.SchurStrictPositivity

/-! # Existence and uniqueness of the real Cholesky factorization -/

@[expose] public section

namespace WantedExt.LinearAlgebra.CholeskyWanted

open scoped Matrix

/-- Every real symmetric positive-definite matrix `A` has exactly one upper-triangular
factor `R` with strictly positive diagonal entries satisfying `A = Rᵀ * R`.
Conversely, an upper-triangular real matrix with nonzero diagonal entries has a
symmetric positive-definite Gram matrix. Over `ℝ`, `Matrix.PosDef` includes symmetry.
The dimension `n` is arbitrary, including zero.

Sources: T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*,
Theorem 2.9.3; R. van de Geijn and M. Myers,
*Advanced Linear Algebra: Foundations to Frontiers*, Theorem 5.4.2.1. -/
public theorem_wanted cholesky_factorization {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (A.PosDef → ∃! R : Matrix (Fin n) (Fin n) ℝ,
      R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧ A = Rᵀ * R) ∧
    (∀ R : Matrix (Fin n) (Fin n) ℝ,
      R.IsUpperTriangular → (∀ i, R i i ≠ 0) → (Rᵀ * R).PosDef)

end WantedExt.LinearAlgebra.CholeskyWanted
