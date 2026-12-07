/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Basic

/-!
# Chosen inverse naturality and mates

For actual adjoint equivalences, the inverse morphism of the chosen
inverse-naturality isomorphism is the native mate of the forward square.
The underlying adjunctions retain the given units and counits.

The comparison requires actual adjoint equivalences; it does not assert
triangle identities for arbitrary specified equivalence data.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.Equivalence

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]
variable {PX QX PY QY : B}

/-- The inverse chosen naturality square is the native mate of its forward hom. -/
theorem inverseNaturalityIso_inv_eq_mate
    (eX : PX ≌ QX) (eY : PY ≌ QY)
    (p : PX ⟶ PY) (q : QX ⟶ QY)
    (n : p ≫ eY.hom ≅ eX.hom ≫ q) :
    (SpecifiedEquivalence.inverseNaturalityIso eX.toSpecified eY.toSpecified p q n).inv =
      mateEquiv eX.toAdjunction eY.toAdjunction n.hom := by
  rw [mateEquiv_apply']
  simp only [Equivalence.toAdjunction_unit, Equivalence.toAdjunction_counit]
  dsimp only [SpecifiedEquivalence.inverseNaturalityIso,
    SpecifiedEquivalence.bendL, SpecifiedEquivalence.bendR,
    Equivalence.toSpecified, SpecifiedEquivalence.ofEquivalence,
    bicategoricalIsoComp, bicategoricalComp,
    Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso]
  bicategory

end CategoryTheory.Bicategory.Equivalence
