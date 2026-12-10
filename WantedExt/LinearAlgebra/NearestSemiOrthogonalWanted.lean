/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.LinearAlgebra.Matrix.NearestSemiOrthogonal

/-! # Nearest semi-orthogonal matrices -/

@[expose] public section

namespace WantedExt.LinearAlgebra.NearestSemiOrthogonalWanted

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius

/-- **Thin singular value decomposition of a real matrix.**
The matrices `U` and `V` each have `min m n`
orthonormal columns (`Uᵀ * U = 1` and `Vᵀ * V = 1`), the weights `σ` are
nonnegative, and `G = U * diagonal σ * Vᵀ`. Columns for zero singular values are
included; ordering the weights is unnecessary. -/
def IsThinSVD {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin (min m n)) ℝ)
    (V : Matrix (Fin n) (Fin (min m n)) ℝ) (σ : Fin (min m n) → ℝ) : Prop :=
  Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 ≤ σ i) ∧
    G = U * Matrix.diagonal σ * Vᵀ

/-- **Nearest semi-orthogonal matrices.** For a real `m × n` matrix `G`, put
`k = min m n`. Every semi-orthogonal `A` has squared Frobenius distance
`k - 2 * trace (Aᵀ * G) + ‖G‖²`, and its trace pairing with `G` is bounded by
the sum of the singular values. For every thin SVD `G = U * diagonal σ * Vᵀ`,
the product `U * Vᵀ` attains the nearest semi-orthogonal matrix, including
all zero-singular-value slots. At deficient rank, a zero weight exists, and
negating every right singular vector with zero weight preserves the SVD and
gives a distinct minimizer.
The minimizer is unique exactly at rank `k`; then it is `Matrix.polarFactor G`.
The dimensions may be zero.

Source: J. Bernstein and L. Newhouse, *Old Optimizer, New Norm: An Anthology*,
arXiv:2409.20325v2, Proposition 4, equation (17), and Appendix B, equations (44)–(47).

Source: N. J. Higham, *Functions of Matrices: Theory and Computation*,
SIAM (2008), Chapter 8, Theorems 8.3–8.4. -/
public theorem_wanted nearest_semi_orthogonal {m n : ℕ}
    (G : Matrix (Fin m) (Fin n) ℝ) :
    let k := min m n
    (∀ A : Matrix (Fin m) (Fin n) ℝ, Matrix.IsSemiOrthogonal A →
      ‖A - G‖ ^ (2 : ℕ) = (k : ℝ) - 2 * Matrix.trace (Aᵀ * G) + ‖G‖ ^ (2 : ℕ)) ∧
    (∀ (U : Matrix (Fin m) (Fin k) ℝ) (V : Matrix (Fin n) (Fin k) ℝ)
        (σ : Fin k → ℝ), IsThinSVD G U V σ →
      (∀ A : Matrix (Fin m) (Fin n) ℝ, Matrix.IsSemiOrthogonal A →
        Matrix.trace (Aᵀ * G) ≤ ∑ i, σ i) ∧
      Matrix.IsNearestSemiOrthogonal G (U * Vᵀ) ∧
      (G.rank < k → (∃ j : Fin k, σ j = 0) ∧
        let V' : Matrix (Fin n) (Fin k) ℝ :=
          Matrix.of fun i l => if σ l = 0 then -V i l else V i l
        IsThinSVD G U V' σ ∧ Matrix.IsNearestSemiOrthogonal G (U * V'ᵀ) ∧
          U * V'ᵀ ≠ U * Vᵀ)) ∧
    ((∃! A : Matrix (Fin m) (Fin n) ℝ, Matrix.IsNearestSemiOrthogonal G A) ↔ G.rank = k) ∧
    (G.rank = k → ∀ A : Matrix (Fin m) (Fin n) ℝ,
      Matrix.IsNearestSemiOrthogonal G A ↔ A = Matrix.polarFactor G)

end WantedExt.LinearAlgebra.NearestSemiOrthogonalWanted
