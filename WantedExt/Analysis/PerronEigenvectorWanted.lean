/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Matrix.Basic
public import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
public import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusMonotone

@[expose] public section

namespace WantedExt.Analysis.PerronEigenvectorWanted

open MathlibExt.LinearAlgebra.Matrix.PerronFrobeniusWanted

/-- **Perron eigenvector of a nonnegative matrix.** Let $B$ be a real square matrix with rows and
columns indexed by a nonempty finite set, with nonnegative entries (not necessarily irreducible).
Then the spectral radius of $B$ is an eigenvalue of $B$: there is a vector $u \ne 0$ with
nonnegative entries such that $B u = \rho(B) u$, where $\rho(B)$ is
`(spectralRadius ℂ (toComplexMatrix B)).toReal`, the real part of the spectral radius of the
complexification of $B$.

This is the weak form of the Perron–Frobenius theorem; for irreducible $B$ the eigenvalue is
simple and $u$ can be taken strictly positive.

Source: Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §1.10,
Theorem 1.25 and the relaxed version for reducible matrices stated after it, as used in the proof
of Theorem 1.29. <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
-/
theorem_wanted perron_eigenvector_nonneg {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (B : Matrix n n ℝ) (hB : ∀ i j, 0 ≤ B i j) :
    ∃ u : n → ℝ, u ≠ 0 ∧ (∀ i, 0 ≤ u i) ∧
      B.mulVec u = (spectralRadius ℂ (toComplexMatrix B)).toReal • u

end WantedExt.Analysis.PerronEigenvectorWanted
