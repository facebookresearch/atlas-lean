/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

@[expose] public section

open Polynomial
open scoped BigOperators

namespace MathlibExt.Algebra.PolynomialDiscriminantRootsWanted

/-- The product of the squared differences of an indexed family, with one factor for each
unordered pair of distinct indices. The indexing retains repeated values, as polynomial roots
must be counted with multiplicity. -/
public def rootDifferenceSquareProduct {B : Type*} [CommRing B] {n : ℕ} (α : Fin n → B) : B :=
  ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2

/-- **The squared root-difference product is symmetric.** Permuting an indexed family does not
change the product of the squared differences over its unordered pairs.

Source: [J. S. Milne, *Fields and Galois Theory* (Theorem 5.36 and the application after
Remark 5.37(b), p. 79)][milne2022fields]. -/
public theorem_wanted rootDifferenceSquareProduct_comp_perm {B : Type*} [CommRing B] {n : ℕ}
    (α : Fin n → B) (σ : Equiv.Perm (Fin n)) :
    rootDifferenceSquareProduct (α ∘ σ) = rootDifferenceSquareProduct α

/-- **The discriminant of a monic split polynomial is the squared root-difference product.**
Let `R` and `B` be commutative rings and let `φ : R →+* B` be injective. If the monic polynomial
`P : R[X]` factors over `B` as `∏ i, (X - C (α i))`, then the image of `P.discr` in `B` is the
product of `(α i - α j)²` over unordered pairs of root indices. Thus this symmetric expression in
the roots belongs to the embedded copy of `R` in `B`.

The roots are indexed and therefore counted with multiplicity; no separability or distinctness
hypothesis is imposed. For zero or one root the product is empty and both sides are `1`.

The source defines the discriminant as this product of root differences and shows that it lies
in `R`. The source does not prove that this element of `R` is `Polynomial.discr`, which Mathlib
defines through a modified Sylvester matrix of `P` and its derivative.

Source: [J. S. Milne, *Fields and Galois Theory* (Theorem 5.36 and the application after
Remark 5.37(b), p. 79)][milne2022fields]. -/
public theorem_wanted map_discr_eq_rootDifferenceSquareProduct {R B : Type*} [CommRing R]
    [CommRing B] (φ : R →+* B) (hφ : Function.Injective φ) {n : ℕ} (P : R[X]) (hP : P.Monic)
    (α : Fin n → B) (hfactor : P.map φ = ∏ i, (X - C (α i))) :
    φ P.discr = rootDifferenceSquareProduct α

end MathlibExt.Algebra.PolynomialDiscriminantRootsWanted
