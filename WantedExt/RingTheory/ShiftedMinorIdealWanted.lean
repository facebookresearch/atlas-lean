/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.ExteriorPower.DeterminantalIdeal
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Single
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Presentation independence of shifted minor ideals

For a finitely generated module over a commutative ring, the ideal of minors of size `n - k`
in a relation matrix with `n` rows is independent of the chosen presentation: any two
presentations give the same ideal. This is the well-definedness of Fitting ideals.

## References

* The Stacks Project, Tag 07Z8 (independence of the presentation).
  https://stacks.math.columbia.edu/tag/07Z8
* The Stacks Project, Tag 07Z7 (minor conventions).
  https://stacks.math.columbia.edu/tag/07Z7
-/

set_option autoImplicit false

@[expose] public section

namespace WantedExt.RingTheory.ShiftedMinorIdealWanted

/-- **Presentation independence of the ideals of shifted minors.** Let $M$ be a finitely
generated module over a commutative ring $R$. For two presentations of $M$, with $n$ and $n'$
generators and relation matrices $A$ and $B$ (rows indexing generators, columns indexing
relations, with possibly infinite column sets), and every $k : \mathbb{N}$, the ideal of
$(n-k)$-minors of $A$ equals the ideal of $(n'-k)$-minors of $B$. Sizes are truncated
subtraction on $\mathbb{N}$: size $0$ gives the unit ideal, and a positive size with no minor
gives the zero ideal, as in `Matrix.minorIdeal`.
Source: The Stacks Project, Tag 07Z8 (https://stacks.math.columbia.edu/tag/07Z8). -/
public theorem_wanted shiftedMinorIdealPresentationIndependence
    {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {n n' : ℕ} {J J' : Type*}
    (A : Matrix (Fin n) J R) (B : Matrix (Fin n') J' R)
    (f : (J →₀ R) →ₗ[R] (Fin n → R)) (g : (Fin n → R) →ₗ[R] M)
    (f' : (J' →₀ R) →ₗ[R] (Fin n' → R)) (g' : (Fin n' → R) →ₗ[R] M)
    (hA : ∀ (i : Fin n) (j : J), A i j = f (Finsupp.single j 1) i)
    (hexact : LinearMap.range f = LinearMap.ker g)
    (hsurj : Function.Surjective g)
    (hB : ∀ (i : Fin n') (j : J'), B i j = f' (Finsupp.single j 1) i)
    (hexact' : LinearMap.range f' = LinearMap.ker g')
    (hsurj' : Function.Surjective g')
    (k : ℕ) :
    Matrix.minorIdeal (n - k) A = Matrix.minorIdeal (n' - k) B

end WantedExt.RingTheory.ShiftedMinorIdealWanted
