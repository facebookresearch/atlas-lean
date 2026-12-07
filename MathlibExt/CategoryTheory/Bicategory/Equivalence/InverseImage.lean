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

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Cancelling the chosen unit and counit in an inverse image

An isomorphism to a four-factor inverse image gives the corresponding
composition square. The construction uses the supplied unit and counit,
with every associator and unitor retained. It also applies in a bicategory
of pseudofunctors, where its output is a complete modification isomorphism.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.Equivalence

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]
  {a b c d e : B}

/-- Cancel the original source unit and target counit in an actual inverse image. -/
def unitCounitImageIso (E : Bicategory.Equivalence a b)
    (K : Bicategory.Equivalence e d) (p : a ⟶ c) (q : c ⟶ d)
    {t : b ⟶ e} (h : t ≅ (((E.inv ≫ p) ≫ q) ≫ K.inv)) :
    ((E.hom ≫ t) ≫ K.hom) ≅ p ≫ q :=
  whiskerRightIso (whiskerLeftIso E.hom h) K.hom ≪≫
    whiskerRightIso (α_ E.hom ((E.inv ≫ p) ≫ q) K.inv).symm K.hom ≪≫
    (α_ (E.hom ≫ ((E.inv ≫ p) ≫ q)) K.inv K.hom) ≪≫
    whiskerLeftIso (E.hom ≫ ((E.inv ≫ p) ≫ q)) K.counit ≪≫
    (ρ_ (E.hom ≫ ((E.inv ≫ p) ≫ q))) ≪≫
    (α_ E.hom (E.inv ≫ p) q).symm ≪≫
    whiskerRightIso (α_ E.hom E.inv p).symm q ≪≫
    whiskerRightIso (whiskerRightIso E.unit.symm p) q ≪≫
    whiskerRightIso (λ_ p) q

end CategoryTheory.Bicategory.Equivalence
