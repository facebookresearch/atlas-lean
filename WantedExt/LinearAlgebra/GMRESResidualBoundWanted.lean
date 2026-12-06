/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.NumericalLinearAlgebra.GMRESResidualBound

@[expose] public section

namespace WantedExt.LinearAlgebra.GMRESResidualBoundWanted

open Matrix Polynomial
open Cslib.Algorithms.NumericalLinearAlgebra.GMRES
open scoped Matrix.Norms.L2Operator

/-- **GMRES residual bound for diagonalizable real matrices.** If
`A = V diag(e) V⁻¹` over `ℂ`, every `m`-th GMRES iterate has Euclidean residual at most
`‖V‖₂ ‖V⁻¹‖₂ ε(m)` times the initial residual norm. Here `ε(m)` is the attained minimum
of `maxᵢ |p(eᵢ)|` over real polynomials of degree at most `m` with `p(0) = 1`.
Allowing complex coefficients gives the same minimum. A unitary diagonalization,
available for normal matrices, removes the condition-number factor. For an empty
eigenvalue list, the maximum is interpreted as zero.

Source: Y. Saad, *Iterative Methods for Sparse Linear Systems*, second edition,
SIAM, 2003, §6.11.4, Lemma 6.31 and Proposition 6.32:
https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf.
See also MIT 18.335J/6.7310J, Fall 2025, Lecture 17:
https://github.com/mitmath/18335/blob/b04d12e294ea84895413e7d096eb7c72ea8b912d/README.md. -/
public theorem_wanted gmres_residual_bound_diagonalizable {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b x₀ x : Fin n → ℝ} {m : ℕ}
    (hx : IsGMRESIterate A b x₀ m x)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (e : Fin n → ℂ)
    (hA : A.map Complex.ofRealHom = (V : Matrix (Fin n) (Fin n) ℂ) * diagonal e *
      (↑V⁻¹ : Matrix (Fin n) (Fin n) ℂ)) :
    (∃ p : ℝ[X], p.natDegree ≤ m ∧ p.eval 0 = 1 ∧
      ‖(fun j => (p.map Complex.ofRealHom).eval (e j))‖ = spectralPolynomialFactor e m) ∧
    (∀ q : ℂ[X], q.natDegree ≤ m → q.eval 0 = 1 →
      spectralPolynomialFactor e m ≤ ‖(fun j => q.eval (e j))‖) ∧
    (‖(WithLp.toLp 2 (b - A *ᵥ x) : EuclideanSpace ℝ (Fin n))‖ ≤
      ‖(V : Matrix (Fin n) (Fin n) ℂ)‖ * ‖(↑V⁻¹ : Matrix (Fin n) (Fin n) ℂ)‖ *
        spectralPolynomialFactor e m *
          ‖(WithLp.toLp 2 (b - A *ᵥ x₀) : EuclideanSpace ℝ (Fin n))‖) ∧
    ((V : Matrix (Fin n) (Fin n) ℂ) ∈ unitary (Matrix (Fin n) (Fin n) ℂ) →
      ‖(WithLp.toLp 2 (b - A *ᵥ x) : EuclideanSpace ℝ (Fin n))‖ ≤
        spectralPolynomialFactor e m *
          ‖(WithLp.toLp 2 (b - A *ᵥ x₀) : EuclideanSpace ℝ (Fin n))‖)

end WantedExt.LinearAlgebra.GMRESResidualBoundWanted
