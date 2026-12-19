/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Primitive decomposition of polynomials over a fraction field

Every polynomial over the field of fractions of a unique factorization domain is a
constant times a primitive polynomial, with the constant unique up to a unit and a
membership criterion.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace WantedExt.RingTheory.FractionPolynomialPrimitiveWanted

universe u

/-- Every polynomial `f` over the field of fractions `F` of a unique factorization domain
`A` is `C c * map f1` for a constant `c ∈ F` and a primitive `f1 ∈ A[X]`; the constant is
unique up to a unit of `A`, and `f ∈ A[X]` iff `c ∈ A`.

Source: J. S. Milne, _A Primer of Commutative Algebra_ v4.03, §4 p.16, paragraph between
Prop. 4.5 and Prop. 4.6 (https://www.jmilne.org/math/xnotes/CA.pdf); also _Fields and
Galois Theory_ v5.10, Ch.9 "Gauss's lemma" p.118
(https://www.jmilne.org/math/CourseNotes/FT.pdf). -/
public theorem_wanted primitiveDecomposition
    {A F : Type u} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    (f : Polynomial F) :
    ∃ c : F, ∃ f1 : Polynomial A, f1.IsPrimitive ∧
      Polynomial.C c * Polynomial.map (algebraMap A F) f1 = f ∧
      (∀ c' : F, ∀ f1' : Polynomial A, f1'.IsPrimitive →
        Polynomial.C c' * Polynomial.map (algebraMap A F) f1' = f →
        ∃ u : A, IsUnit u ∧ c' = algebraMap A F u * c) ∧
      ((∃ f0 : Polynomial A, Polynomial.map (algebraMap A F) f0 = f) ↔
        ∃ a : A, algebraMap A F a = c)

end WantedExt.RingTheory.FractionPolynomialPrimitiveWanted
