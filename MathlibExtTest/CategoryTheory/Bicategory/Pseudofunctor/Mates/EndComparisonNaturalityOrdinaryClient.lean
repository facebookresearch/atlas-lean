/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates.EndComparisonNaturality

/-!
# Ordinary clients of endomorphism comparison naturality

These examples use the naturality statement through an ordinary import, so they
see exactly the exposed surface of
`MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates.EndComparisonNaturality`.

The single public declaration is exercised at independent bicategory universe
levels, in the orientation the module states: the conjugated source
endomorphism functor on the left of the square and the target endomorphism
functor on the right. The supplied caps are preserved: the comparison is read
at the given adjoint equivalence `e` and the given identification
`γ : η.app a ≅ e.hom`, the same selected counit as the tensor component, and
nothing is adjointified or replaced. The closing example reads the square
through the two functors' own `map`, which is how a downstream naturality
consumer sees it.
-/

set_option autoImplicit false

noncomputable section

namespace MathlibExtTest.Bicategory.Pseudofunctor.EndComparisonNaturalityOrdinaryClient

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.StrongTrans

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B₀ : Type u₁} [Bicategory.{w₁, v₁} B₀]
  {C₀ : Type u₂} [Bicategory.{w₂, v₂} C₀]
  (P Q : B₀ ⥤ᵖ C₀) (η : P ⟶ Q) (a : B₀)
  (e : P.obj a ≌ Q.obj a) (γ : η.app a ≅ e.hom)

/-- Naturality of the chosen endomorphism comparison in its two-cell argument,
in the stated orientation. -/
example {X Y : a ⟶ a} (f : X ⟶ Y) :
    (P.toPrelaxFunctor.mapFunctor a a ⋙
        Bicategory.EndConjugation.conjugationFunctor e).map f ≫
      (endComparisonComponent P Q η a e γ Y).hom =
      (endComparisonComponent P Q η a e γ X).hom ≫
        (Q.toPrelaxFunctor.mapFunctor a a).map f :=
  endComparisonComponent_natural P Q η a e γ f

/-- The source leg of the square is the supplied double whiskering by the
inverse and forward legs of the given adjoint equivalence. -/
example {X Y : a ⟶ a} (f : X ⟶ Y) :
    (P.toPrelaxFunctor.mapFunctor a a ⋙
        Bicategory.EndConjugation.conjugationFunctor e).map f =
      Bicategory.whiskerLeft e.inv
        (Bicategory.whiskerRight (P.map₂ f) e.hom) :=
  rfl

/-- The target leg of the square is the plain two-cell image under `Q`. -/
example {X Y : a ⟶ a} (f : X ⟶ Y) :
    (Q.toPrelaxFunctor.mapFunctor a a).map f = Q.map₂ f :=
  rfl

/-- Read through both legs, the square is the naturality equation a downstream
consumer applies, with the supplied counit retained inside the comparison. -/
example {X Y : a ⟶ a} (f : X ⟶ Y) :
    Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerRight (P.map₂ f) e.hom) ≫
        (endComparisonComponent P Q η a e γ Y).hom =
      (endComparisonComponent P Q η a e γ X).hom ≫ Q.map₂ f :=
  endComparisonComponent_natural P Q η a e γ f

end MathlibExtTest.Bicategory.Pseudofunctor.EndComparisonNaturalityOrdinaryClient

end

#print axioms CategoryTheory.Pseudofunctor.StrongTrans.endComparisonComponent_natural
