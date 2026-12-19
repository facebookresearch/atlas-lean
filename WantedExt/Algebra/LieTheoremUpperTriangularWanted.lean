/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Lie's theorem: upper-triangular form
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace MathlibExt.Algebra.LieTheoremUpperTriangularWanted

/-- **Lie's theorem: a solvable Lie algebra acts by upper-triangular matrices.**
Let `k` be an algebraically closed field of characteristic zero, `L` a finite-dimensional
solvable Lie algebra over `k`, and `V` a finite-dimensional representation of `L` over `k`.
Then `V` has a basis `b` indexed by `Fin (Module.finrank k V)` such that each operator
`LieModule.toEnd k L V x` sends each basis vector `b i` into the span of the basis vectors
`b j` with `j ≤ i`; equivalently, the matrix of every `LieModule.toEnd k L V x` in the
basis `b` is upper triangular. The case `V = 0` is included, with the basis over `Fin 0`.

Source: J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013),
https://www.jmilne.org/math/CourseNotes/LAG.pdf, Chapter I, §3, Theorem 3.7 and equation (24),
p. 35, with the convention at the start of §3 that all Lie algebras and representations are
finite-dimensional over `k`; proof on p. 38. -/
public theorem_wanted lie_theorem_upperTriangular
    (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (L : Type*) [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
      [LieAlgebra.IsSolvable L]
    (V : Type*) [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
      [FiniteDimensional k V] :
    ∃ b : Module.Basis (Fin (Module.finrank k V)) k V,
      (∀ (x : L) (i : Fin (Module.finrank k V)),
        LieModule.toEnd k L V x (b i) ∈ Submodule.span k (b '' {j | j ≤ i})) ∧
      ∀ x : L, (LinearMap.toMatrix b b (LieModule.toEnd k L V x)).IsUpperTriangular

end MathlibExt.Algebra.LieTheoremUpperTriangularWanted
