/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates.EndComparisonTensor

/-!
# Ordinary clients of the endomorphism comparison

These examples use the endomorphism comparison through an ordinary import, so
they see exactly the exposed surface of
`MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates.EndComparisonTensor`.

Both public declarations are exercised at arbitrary bicategories. The supplied
caps are preserved exactly: the component is read at the given adjoint
equivalence `e` and the given identification `γ` of the transformation
component with its forward leg, and the tensor equation is restated in full,
with the lax monoidal structure maps of the conjugated and target endomorphism
functors on the sides where the module states them. Nothing is adjointified and
no component is replaced.
-/

set_option autoImplicit false

noncomputable section

namespace MathlibExtTest.Bicategory.Pseudofunctor.EndComparisonTensorOrdinaryClient

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open CategoryTheory.MonoidalCategory
open CategoryTheory.Pseudofunctor.StrongTrans

universe wB vB uB wC vC uC

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  (P Q : B ⥤ᵖ C) (η : P ⟶ Q) (a : B)
  (e : P.obj a ≌ Q.obj a) (γ : η.app a ≅ e.hom)

/-- The comparison component, between the conjugated source endomorphism
functor and the target endomorphism functor. -/
example (X : a ⟶ a) :
    @Iso (Q.obj a ⟶ Q.obj a) (Bicategory.homCategory _ _)
      ((P.toPrelaxFunctor.mapFunctor a a ⋙
        Bicategory.EndConjugation.conjugationFunctor e).obj X)
      ((Q.toPrelaxFunctor.mapFunctor a a).obj X) :=
  endComparisonComponent P Q η a e γ X

/-- The comparison is the supplied six-stage word: the identification `γ`
backwards, the naturality square of `η`, the identification forwards, the
inverse associator, the supplied counit of `e`, and the left unitor. -/
example (X : a ⟶ a) :
    endComparisonComponent P Q η a e γ X =
      Bicategory.whiskerLeftIso e.inv
          (Bicategory.whiskerLeftIso (P.map X) γ.symm) ≪≫
        Bicategory.whiskerLeftIso e.inv (η.naturality X) ≪≫
        Bicategory.whiskerLeftIso e.inv
          (Bicategory.whiskerRightIso γ (Q.map X)) ≪≫
        (Bicategory.associator e.inv e.hom (Q.map X)).symm ≪≫
        Bicategory.whiskerRightIso e.counit (Q.map X) ≪≫
        Bicategory.leftUnitor (Q.map X) :=
  rfl

/-- The tensor equation of the comparison, stated in full against the lax
monoidal structure maps of both endomorphism functors. -/
example (X Y : a ⟶ a) :
    Functor.LaxMonoidal.μ
        (P.toPrelaxFunctor.mapFunctor a a ⋙
          Bicategory.EndConjugation.conjugationFunctor e) X Y ≫
      (endComparisonComponent P Q η a e γ (X ⊗ Y)).hom =
    ((endComparisonComponent P Q η a e γ X).hom ⊗ₘ
      (endComparisonComponent P Q η a e γ Y).hom) ≫
      Functor.LaxMonoidal.μ (Q.toPrelaxFunctor.mapFunctor a a) X Y :=
  endComparisonComponent_tensor P Q η a e γ X Y

end MathlibExtTest.Bicategory.Pseudofunctor.EndComparisonTensorOrdinaryClient

end

#print axioms CategoryTheory.Pseudofunctor.StrongTrans.endComparisonComponent
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.endComparisonComponent_tensor
