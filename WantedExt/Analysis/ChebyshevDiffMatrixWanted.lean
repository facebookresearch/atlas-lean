/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Numerical.ChebyshevDifferentiation
public import MathlibExt.Analysis.Approximation.ChebyshevSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Lagrange

/-!
# First-order Chebyshev spectral differentiation matrix (wanted)

The real differentiation matrix `D_N` mapping values at the Chebyshev points to the
derivatives of the polynomial interpolant there (Trefethen §8.2), as the entrywise real
part of the existing complex `chebDifferentiation`, pinned by its scalar-extension equality
and defining property `(D_N v)_j = q'(x_j)`.
-/

@[expose] public section

namespace WantedExt.Analysis.ChebyshevDiffMatrixWanted

/-- Real restriction of the existing complex Chebyshev differentiation matrix: entrywise
real part of `MathlibExt.Analysis.Numerical.chebDifferentiation`. Column `j` is the real
part of the derivative of the interpolant of the `j`-th unit vector, evaluated at each
node in order from `cos 0` to `cos π`. At grid order zero the one node is `1` and the
matrix is zero. -/
public noncomputable def chebDiffMatrix (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j => (MathlibExt.Analysis.Numerical.chebDifferentiation N i j).re

/-- **First-order Chebyshev spectral differentiation matrix.** For `N ≥ 1` (`NeZero N`),
`chebDiffMatrix N` is the `(N + 1) × (N + 1)` real matrix `D_N` mapping the values
`v = (v_0, …, v_N)` of a function at the Chebyshev (extreme) points `x_j = cos (j * π / N)`,
`j = 0, …, N` (`Polynomial.Chebyshev.node`), to the derivatives of their polynomial
interpolant at the same points: `(D_N v)_j = q'(x_j)`, where `q` is the unique polynomial
of degree at most `N` with `q (x_j) = v_j` for all `j` (Trefethen (8.2.1)). It is the
entrywise real part of the existing complex `chebDifferentiation`, hence its scalar
extension. It is exact on polynomials of degree at most `N`, so `D_N ^ (N + 1) = 0`.

Sources: L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial
Differential Equations*, 1996, Section 8.2, "Chebyshev differentiation matrices",
https://people.maths.ox.ac.uk/trefethen/pdetext.html. -/
public theorem_wanted chebDiffMatrix_spec (N : ℕ) [NeZero N] :
    (∀ i j : Fin (N + 1),
      ((chebDiffMatrix N i j : ℝ) : ℂ) =
        MathlibExt.Analysis.Numerical.chebDifferentiation N i j) ∧
    (∀ (v : Fin (N + 1) → ℝ) (j : Fin (N + 1)),
      Matrix.mulVec (chebDiffMatrix N) v j =
        (Lagrange.interpolate Finset.univ
          (fun i : Fin (N + 1) => Polynomial.Chebyshev.node N i) v).derivative.eval
          (Polynomial.Chebyshev.node N j)) ∧
    (chebDiffMatrix N ^ (N + 1) = 0) ∧
    ∀ (p : Polynomial ℝ) (_ : p.degree ≤ (N : WithBot ℕ)) (j : Fin (N + 1)),
      Matrix.mulVec (chebDiffMatrix N) (fun i => p.eval (Polynomial.Chebyshev.node N i)) j =
        p.derivative.eval (Polynomial.Chebyshev.node N j)

end WantedExt.Analysis.ChebyshevDiffMatrixWanted
