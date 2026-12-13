/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Gauss's lemma: factorizations over the field of fractions descend to the ring

Let `A` be a unique factorization domain with field of fractions `F`. A factorization of a
polynomial `f ∈ A[X]` into two nonconstant polynomials over `F` yields a factorization of `f`
into two nonconstant polynomials over `A`.
-/

@[expose] public section

namespace WantedExt.RingTheory.GaussLemmaFactorizationWanted

open Polynomial

/-- **Gauss's lemma.** Let `A` be a unique factorization domain with field of fractions `F`,
and let `f ∈ A[X]`. If `f = g * h` for two nonconstant polynomials `g, h ∈ F[X]`, then
`f = g' * h'` for two nonconstant polynomials `g', h' ∈ A[X]`.

Source: J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, Proposition 4.5, p. 16
(https://www.jmilne.org/math/xnotes/CA.pdf); also *Fields and Galois Theory*, version 5.10,
item 9.22, p. 118 and Proposition 1.13, p. 12
(https://www.jmilne.org/math/CourseNotes/FT.pdf). -/
public theorem_wanted gaussLemmaFactorization {A F : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [Field F] [Algebra A F] [IsFractionRing A F]
    {f : A[X]} {g h : F[X]} (hmap : f.map (algebraMap A F) = g * h)
    (hg : 0 < g.degree) (hh : 0 < h.degree) :
    ∃ g' h' : A[X], 0 < g'.degree ∧ 0 < h'.degree ∧ f = g' * h'

end WantedExt.RingTheory.GaussLemmaFactorizationWanted
