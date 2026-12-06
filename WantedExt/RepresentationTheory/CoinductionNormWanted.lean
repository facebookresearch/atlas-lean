/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.RepresentationTheory.FiniteIndex

@[expose] public section

universe u

open CategoryTheory

namespace MathlibExt.RepresentationTheory.CoinductionNormWanted

/-- For a finite-index subgroup `H` of `G` and a `k`-linear representation `A`, the unit
`A ⟶ Coind_H^G(Res_H A)` of `Res_H ⊣ Coind_H^G`, composed with the counit
`Coind_H^G(Res_H A) ⟶ A` of `Coind_H^G ⊣ Res_H`, is multiplication by `H.index`.
The unit sends `a` to `g ↦ g • a`, and the counit is the coset norm.
The `DecidableRel` instance is required by the finite-index coinduction adjunction API;
it is available classically and imposes no additional mathematical restriction.

Source: J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, proof of
Proposition 1.30, p. 70, https://www.jmilne.org/math/CourseNotes/CFT.pdf. -/
public theorem_wanted resCoindUnit_comp_coindResCounit
    (k G : Type u) [CommRing k] [Group G] (H : Subgroup G) [H.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel H)] (A : Rep.{u} k G) :
    (Rep.resCoindAdjunction k H.subtype).unit.app A ≫
        (Rep.coindResAdjunction k H).counit.app A = H.index • 𝟙 A

end MathlibExt.RepresentationTheory.CoinductionNormWanted
