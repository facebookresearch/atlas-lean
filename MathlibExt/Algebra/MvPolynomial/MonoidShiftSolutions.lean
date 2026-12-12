/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.MvPolynomial.MonoidShifts

/-!
# Solutions of systems of `M`-polynomial equations

A tuple `x` in an `M`-ring `B` solves a system `F` of `M`-polynomials over `A`, for an equivariant
ring homomorphism `h : A → B`, when the unique equivariant extension of `h` sending each unknown
`X_i` to `x i` (`MPolynomial.lift`) maps every member of `F` to zero.

See G. Pogudin, T. Scanlon and M. Wibmer, *Solving difference equations in sequences:
universality and undecidability*, [arXiv:1909.03239v2](https://arxiv.org/abs/1909.03239v2),
§2, Definitions 2.4, 2.10 and 2.11.
-/

@[expose] public section

namespace MPolynomial

variable {M A B ι : Type*} [Monoid M] [CommRing A] [MulSemiringAction M A] [CommRing B]
  [MulSemiringAction M B]

/-- **Solution of a system of `M`-polynomial equations.** For an equivariant ring homomorphism
`h : A → B` between rings with actions of the monoid `M`, a family `x` of elements of `B` is a
solution of the system `F = 0`, for a set `F` of `M`-polynomials over `A`, when every element of
`F` vanishes under the equivariant ring homomorphism out of the `M`-polynomials that extends `h`
and takes each unknown `X_i` to `x i`; this homomorphism is unique (`MPolynomial.lift`), and the
image of `f` under it is the value `f(x)`. The unknowns are indexed by an arbitrary type `ι`; the
finitely many unknowns `X_1, …, X_n` of the source are the case `ι = Fin n`. (Pogudin, Scanlon
and Wibmer, *Solving difference equations in sequences: universality and undecidability*,
arXiv:1909.03239v2, §2, Definitions 2.4, 2.10 and 2.11; Definition 2.4 is the case of difference
rings, `M = ℕ`.) -/
def IsSolution (h : A →+*[M] B) (F : Set (MPolynomial M A ι)) (x : ι → B) : Prop :=
  ∀ f ∈ F, (lift ι h x).1 f = 0

end MPolynomial
