/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

namespace WantedExt.FieldTheory.PurelyTranscendentalWanted

universe u v

/-- **Purely transcendental extension.** Let `k : Type u` be a field and `K : Type v` a field
with a `k`-algebra structure (`Algebra k K`). Then `K / k` is *purely transcendental* when
there exists a type `ι : Type v` in the same universe as `K` and a `k`-algebra isomorphism
`K ≃ₐ[k] FractionRing (MvPolynomial ι k)`; that is, `K` is isomorphic, as an extension of
`k`, to the field of fractions of a polynomial ring over `k` in variables indexed by `ι`,
where `ι` may be empty or infinite.

Source: The Stacks Project, Section 9.26 (Transcendence), Definition 9.26.1, third clause,
Tag 030E, https://stacks.math.columbia.edu/tag/030E.

Source: J. S. Milne, *Fields and Galois Theory*, version 5.10 (September 2022), Chapter 9
(Transcendental Extensions), Remark 9.2, p. 113, https://www.jmilne.org/math/CourseNotes/FT.pdf. -/
public def_wanted IsPurelyTranscendental (k : Type u) (K : Type v) [Field k] [Field K]
    [Algebra k K] :
    { p : Prop // p ↔ ∃ (ι : Type v), Nonempty (K ≃ₐ[k] FractionRing (MvPolynomial ι k)) }

end WantedExt.FieldTheory.PurelyTranscendentalWanted
