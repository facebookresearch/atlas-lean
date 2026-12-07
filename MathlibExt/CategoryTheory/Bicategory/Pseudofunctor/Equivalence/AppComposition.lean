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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Whiskering
public import MathlibExt.CategoryTheory.Bicategory.Adjunction.Equivalence
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates.ChoiceTransport

/-!
# Complete adjunction components of pseudofunctor equivalences

Evaluation preserves the selected inverse and both caps under composition
through adjunctions, symmetry, and prewhiskering. These readbacks compare
the given adjoint fields directly.
-/

@[expose] public section

namespace CategoryTheory

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB wC vC uC

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

/-- Composition through adjunctions retains the full selected point adjunction. -/
theorem Bicategory.Equivalence.appEquiv_transViaAdjunction
    {P Q R : A ⥤ᵖ B} (E : Bicategory.Equivalence P Q)
    (F : Bicategory.Equivalence Q R) (a : A) :
    Bicategory.Equivalence.appEquiv (E.transViaAdjunction F) a =
      (Bicategory.Equivalence.appEquiv E a).transViaAdjunction
        (Bicategory.Equivalence.appEquiv F a) := by
  apply Bicategory.Equivalence.eq_of_fields
    (Bicategory.Equivalence.appEquiv (E.transViaAdjunction F) a)
    ((Bicategory.Equivalence.appEquiv E a).transViaAdjunction
      (Bicategory.Equivalence.appEquiv F a)) rfl rfl
  · apply heq_of_eq
    apply Iso.ext
    change (E.transViaAdjunction F).unit.hom.as.app a =
      ((Bicategory.Equivalence.appEquiv E a).transViaAdjunction
        (Bicategory.Equivalence.appEquiv F a)).unit.hom
    simp only [Bicategory.Equivalence.transViaAdjunction_unit_hom]
    rfl
  · apply heq_of_eq
    apply Iso.ext
    change (E.transViaAdjunction F).counit.hom.as.app a =
      ((Bicategory.Equivalence.appEquiv E a).transViaAdjunction
        (Bicategory.Equivalence.appEquiv F a)).counit.hom
    simp only [Bicategory.Equivalence.transViaAdjunction_counit_hom]
    rfl

/-- Prewhiskering evaluates to the full adjunction at the mapped object. -/
theorem Pseudofunctor.equivPfWhiskerLeft_appEquiv
    (K : A ⥤ᵖ B) {P Q : B ⥤ᵖ C} (E : Bicategory.Equivalence P Q) (a : A) :
    Bicategory.Equivalence.appEquiv (equivPfWhiskerLeft K E) a =
      Bicategory.Equivalence.appEquiv E (K.obj a) := by
  exact Bicategory.Equivalence.eq_of_fields
    (Bicategory.Equivalence.appEquiv (equivPfWhiskerLeft K E) a)
    (Bicategory.Equivalence.appEquiv E (K.obj a)) rfl rfl HEq.rfl HEq.rfl

end CategoryTheory
