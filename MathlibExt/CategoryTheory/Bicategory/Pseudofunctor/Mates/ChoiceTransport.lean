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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.App

/-!
# Chosen adjunction data under mapping, symmetry and evaluation

The complete unit and counit data commute with symmetry and objectwise
evaluation. Mapping through the adjunction-preserving equivalence constructor
retains the actual mapped adjunction. No equality of unrelated choices is used.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]

/-- The mapped equivalence retains the complete adjunction selected by mapping. -/
theorem Pseudofunctor.mapEquivalenceViaAdjunction_toAdjunction
    (F : A ⥤ᵖ B) {a b : A} (e : a ≌ b) :
    (F.mapEquivalenceViaAdjunction e).toAdjunction =
      F.mapAdjunction e.toAdjunction := by
  ext <;> rfl

/-- The adjunction-preserving image commutes with the actual symmetric
equivalence, including its unit and counit. -/
theorem Pseudofunctor.mapEquivalenceViaAdjunction_symm'
    (F : A ⥤ᵖ B) {a b : A} (e : a ≌ b) :
    F.mapEquivalenceViaAdjunction e.symm' =
      (F.mapEquivalenceViaAdjunction e).symm' := by
  apply Bicategory.Equivalence.eq_of_fields
  · rfl
  · rfl
  · apply heq_of_eq
    apply Iso.ext
    change (F.mapId b).inv ≫ (F.map₂ e.counit.inv ≫ (F.mapComp e.inv e.hom).hom) =
      ((F.mapId b).inv ≫ F.map₂ e.counit.inv) ≫ (F.mapComp e.inv e.hom).hom
    exact (Category.assoc _ _ _).symm
  · apply heq_of_eq
    apply Iso.ext
    change (F.mapComp e.hom e.inv).inv ≫ (F.map₂ e.unit.inv ≫ (F.mapId a).hom) =
      ((F.mapComp e.hom e.inv).inv ≫ F.map₂ e.unit.inv) ≫ (F.mapId a).hom
    exact (Category.assoc _ _ _).symm

/-- Evaluation of the symmetric equivalence is the symmetric point
equivalence with the same evaluated unit and counit. -/
theorem Bicategory.Equivalence.appEquiv_symm'
    {P Q : A ⥤ᵖ B} (E : P ≌ Q) (a : A) :
    Bicategory.Equivalence.appEquiv E.symm' a =
      (Bicategory.Equivalence.appEquiv E a).symm' := by
  apply Bicategory.Equivalence.eq_of_fields
  · rfl
  · rfl
  · apply heq_of_eq
    apply Iso.ext
    rfl
  · apply heq_of_eq
    apply Iso.ext
    rfl


end CategoryTheory
