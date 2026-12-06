/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Topology.Instances.Matrix
public import MathlibExt.LinearAlgebra.Matrix.JordanNormalForm

/-! # Convergence of powers of a complex matrix -/

namespace WantedExt.Analysis.MatrixPowersWanted

open Filter Topology

/-- **Convergence of matrix powers.** For a finite complex square matrix `A`, the sequence
`A ^ k`, indexed by natural numbers, converges to the zero matrix if and only if its spectral
radius is strictly less than one. Convergence uses the usual finite-dimensional matrix topology.

Mathlib's `spectralRadius ℂ A` agrees with the maximum of the absolute values of the eigenvalues
when the index type is nonempty. For an empty index type, it is zero and the convergence statement
also holds, extending the result to the zero-dimensional case.

Source: Y. Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003,
§1.8.4, Theorem 1.10 and its proof,
https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf. -/
theorem_wanted tendsto_pow_zero_iff_spectralRadius_lt_one
    {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 0) ↔ spectralRadius ℂ A < 1

end WantedExt.Analysis.MatrixPowersWanted
