/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public noncomputable section

namespace WantedExt.RepresentationTheory.SchurPolynomial

def alternant (R : Type*) [CommRing R] (N : ℕ) (μ : YoungDiagram) :
    MvPolynomial (Fin N) R :=
  Matrix.det (fun i j : Fin N =>
    (MvPolynomial.X i : MvPolynomial (Fin N) R) ^
      (μ.rowLen j.val + (N - 1 - j.val)))

/-- **The Schur polynomial as a quotient of alternants.** Let `R` be a commutative ring,
`N` a natural number, and `μ` a partition with at most `N` nonzero parts. Its parts are
`μ.rowLen j`, extended by zeros. In `R[x₁, …, x_N]`, put
`D_μ(x) = det(x_i ^ (μ_j + N - j))` for `1 ≤ i, j ≤ N`, and let `D₀` use all zero parts.
The Schur polynomial `s_μ` is the polynomial quotient `D_μ / D₀`, specified by
`D₀ * s_μ = D_μ` in the polynomial ring before any evaluation of the variables.
Lean indexes the variables and columns by `Fin N` from zero, so the exponent is
`μ.rowLen j.val + (N - 1 - j.val)` and the zero partition is `(⊥ : YoungDiagram)`.

Source: P. Etingof et al., *Introduction to Representation Theory*, authors' book copy,
§5.21, definition preceding Proposition 5.21.1, p. 131,
https://math.mit.edu/~etingof/reprbook.pdf. -/
public def_wanted schurPolynomial (R : Type*) [CommRing R] (N : ℕ)
    (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ N) :
    {s : MvPolynomial (Fin N) R // alternant R N ⊥ * s = alternant R N μ}

end WantedExt.RepresentationTheory.SchurPolynomial
