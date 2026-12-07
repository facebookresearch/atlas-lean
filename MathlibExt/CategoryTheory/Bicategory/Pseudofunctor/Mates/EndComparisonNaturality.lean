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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates.EndComparisonTensor
import MathlibExt.CategoryTheory.Bicategory.Interchange.Fast

/-!
# Naturality of an endomorphism mate

The endomorphism mate for a strong pseudonatural transformation is natural
at independent bicategory universe levels. It uses the specified adjoint
equivalence and the same selected counit as the tensor component.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory Pseudofunctor MonoidalCategory
open scoped Pseudofunctor.StrongTrans

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B₀ : Type u₁} [Bicategory.{w₁, v₁} B₀]
  {C₀ : Type u₂} [Bicategory.{w₂, v₂} C₀]

/-- The chosen endomorphism mate is natural in its two-cell argument. -/
theorem endComparisonComponent_natural (P Q : B₀ ⥤ᵖ C₀) (η : P ⟶ Q) (a : B₀)
    (e : P.obj a ≌ Q.obj a) (γ : η.app a ≅ e.hom) {X Y : a ⟶ a} (f : X ⟶ Y) :
    (P.toPrelaxFunctor.mapFunctor a a ⋙ EndConjugation.conjugationFunctor e).map f ≫
      (endComparisonComponent P Q η a e γ Y).hom =
      (endComparisonComponent P Q η a e γ X).hom ≫
        (Q.toPrelaxFunctor.mapFunctor a a).map f := by
  have hS : (P.toPrelaxFunctor.mapFunctor a a ⋙
      EndConjugation.conjugationFunctor e).map f =
      Bicategory.whiskerLeft e.inv
        (Bicategory.whiskerRight (P.map₂ f) e.hom) := rfl
  have hT : (Q.toPrelaxFunctor.mapFunctor a a).map f = Q.map₂ f := rfl
  have hY : (endComparisonComponent P Q η a e γ Y).hom =
      (Bicategory.whiskerLeft e.inv
        (Bicategory.whiskerLeft (P.map Y) γ.symm.hom)) ≫
      (Bicategory.whiskerLeft e.inv (η.naturality Y).hom) ≫
      (Bicategory.whiskerLeft e.inv
        (Bicategory.whiskerRight γ.hom (Q.map Y))) ≫
      (Bicategory.associator e.inv e.hom (Q.map Y)).inv ≫
      (Bicategory.whiskerRight e.counit.hom (Q.map Y)) ≫
      (Bicategory.leftUnitor (Q.map Y)).hom := rfl
  have hX : (endComparisonComponent P Q η a e γ X).hom =
      (Bicategory.whiskerLeft e.inv
        (Bicategory.whiskerLeft (P.map X) γ.symm.hom)) ≫
      (Bicategory.whiskerLeft e.inv (η.naturality X).hom) ≫
      (Bicategory.whiskerLeft e.inv
        (Bicategory.whiskerRight γ.hom (Q.map X))) ≫
      (Bicategory.associator e.inv e.hom (Q.map X)).inv ≫
      (Bicategory.whiskerRight e.counit.hom (Q.map X)) ≫
      (Bicategory.leftUnitor (Q.map X)).hom := rfl
  have hη := η.naturality_naturality f
  have hex1 : (Bicategory.whiskerLeft e.inv
        (Bicategory.whiskerRight (P.map₂ f) e.hom)) ≫
      (Bicategory.whiskerLeft e.inv
        (Bicategory.whiskerLeft (P.map Y) γ.symm.hom)) =
      (Bicategory.whiskerLeft e.inv
        (Bicategory.whiskerLeft (P.map X) γ.symm.hom)) ≫
      (Bicategory.whiskerLeft e.inv
        (Bicategory.whiskerRight (P.map₂ f) (η.app a))) := by
    dsimp
    interchange'
  have hex2 : (Bicategory.whiskerLeft e.inv
        (Bicategory.whiskerLeft (η.app a) (Q.map₂ f))) ≫
      (Bicategory.whiskerLeft e.inv
        (Bicategory.whiskerRight γ.hom (Q.map Y))) =
      (Bicategory.whiskerLeft e.inv
        (Bicategory.whiskerRight γ.hom (Q.map X))) ≫
      (Bicategory.whiskerLeft e.inv
        (Bicategory.whiskerLeft e.hom (Q.map₂ f))) := by
    interchange'
  rw [hS, hT, hY, hX]
  change (Bicategory.whiskerLeft e.inv (Bicategory.whiskerRight (P.map₂ f) e.hom)) ≫
      (Bicategory.whiskerLeft e.inv (Bicategory.whiskerLeft (P.map Y) γ.symm.hom)) ≫
      (Bicategory.whiskerLeft e.inv (η.naturality Y).hom) ≫
      (Bicategory.whiskerLeft e.inv (Bicategory.whiskerRight γ.hom (Q.map Y))) ≫
      (Bicategory.associator e.inv e.hom (Q.map Y)).inv ≫
      (Bicategory.whiskerRight e.counit.hom (Q.map Y)) ≫
      (Bicategory.leftUnitor (Q.map Y)).hom =
      ((Bicategory.whiskerLeft e.inv (Bicategory.whiskerLeft (P.map X) γ.symm.hom)) ≫
      (Bicategory.whiskerLeft e.inv (η.naturality X).hom) ≫
      (Bicategory.whiskerLeft e.inv (Bicategory.whiskerRight γ.hom (Q.map X))) ≫
      (Bicategory.associator e.inv e.hom (Q.map X)).inv ≫
      (Bicategory.whiskerRight e.counit.hom (Q.map X)) ≫
      (Bicategory.leftUnitor (Q.map X)).hom) ≫
        Q.map₂ f
  repeat rw [← Category.assoc]
  rw [hex1]
  rw [← Bicategory.whiskerLeft_comp]
  rw [← Bicategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [hη]
  simp only [Bicategory.whiskerLeft_comp]
  simp only [← Category.assoc]
  have eAssoc : ((((Bicategory.whiskerLeft e.inv (Bicategory.whiskerLeft (P.map X) γ.symm.hom)) ≫
      (Bicategory.whiskerLeft e.inv (η.naturality X).hom)) ≫
      (Bicategory.whiskerLeft e.inv (Bicategory.whiskerLeft (η.app a) (Q.map₂ f)))) ≫
      (Bicategory.whiskerLeft e.inv (Bicategory.whiskerRight γ.hom (Q.map Y)))) =
    (((Bicategory.whiskerLeft e.inv (Bicategory.whiskerLeft (P.map X) γ.symm.hom)) ≫
      (Bicategory.whiskerLeft e.inv (η.naturality X).hom)) ≫
      ((Bicategory.whiskerLeft e.inv (Bicategory.whiskerLeft (η.app a) (Q.map₂ f))) ≫
      (Bicategory.whiskerLeft e.inv (Bicategory.whiskerRight γ.hom (Q.map Y))))) :=
    Category.assoc _ _ _
  rw [eAssoc, hex2]
  repeat rw [← Category.assoc]
  have bMig1 : ((((Bicategory.whiskerLeft e.inv (Bicategory.whiskerLeft (P.map X) γ.symm.hom) ≫
      Bicategory.whiskerLeft e.inv (η.naturality X).hom) ≫
      Bicategory.whiskerLeft e.inv (Bicategory.whiskerRight γ.hom (Q.map X))) ≫
      Bicategory.whiskerLeft e.inv (Bicategory.whiskerLeft e.hom (Q.map₂ f))) ≫
      (Bicategory.associator e.inv e.hom (Q.map Y)).inv) =
    (((Bicategory.whiskerLeft e.inv (Bicategory.whiskerLeft (P.map X) γ.symm.hom) ≫
      Bicategory.whiskerLeft e.inv (η.naturality X).hom) ≫
      Bicategory.whiskerLeft e.inv (Bicategory.whiskerRight γ.hom (Q.map X))) ≫
      (Bicategory.whiskerLeft e.inv (Bicategory.whiskerLeft e.hom (Q.map₂ f)) ≫
      (Bicategory.associator e.inv e.hom (Q.map Y)).inv)) :=
    Category.assoc _ _ _
  rw [bMig1, Bicategory.associator_inv_naturality_right]
  repeat rw [← Category.assoc]
  have bMig2 : (((((Bicategory.whiskerLeft e.inv (Bicategory.whiskerLeft (P.map X) γ.symm.hom) ≫
      Bicategory.whiskerLeft e.inv (η.naturality X).hom) ≫
      Bicategory.whiskerLeft e.inv (Bicategory.whiskerRight γ.hom (Q.map X))) ≫
      (Bicategory.associator e.inv e.hom (Q.map X)).inv) ≫
      Bicategory.whiskerLeft (e.inv ≫ e.hom) (Q.map₂ f)) ≫
      Bicategory.whiskerRight e.counit.hom (Q.map Y)) =
    ((((Bicategory.whiskerLeft e.inv (Bicategory.whiskerLeft (P.map X) γ.symm.hom) ≫
      Bicategory.whiskerLeft e.inv (η.naturality X).hom) ≫
      Bicategory.whiskerLeft e.inv (Bicategory.whiskerRight γ.hom (Q.map X))) ≫
      (Bicategory.associator e.inv e.hom (Q.map X)).inv) ≫
      (Bicategory.whiskerLeft (e.inv ≫ e.hom) (Q.map₂ f) ≫
      Bicategory.whiskerRight e.counit.hom (Q.map Y))) :=
    Category.assoc _ _ _
  rw [bMig2, Bicategory.whisker_exchange]
  repeat rw [← Category.assoc]
  have bMig3 : ((((((Bicategory.whiskerLeft e.inv (Bicategory.whiskerLeft (P.map X) γ.symm.hom) ≫
      Bicategory.whiskerLeft e.inv (η.naturality X).hom) ≫
      Bicategory.whiskerLeft e.inv (Bicategory.whiskerRight γ.hom (Q.map X))) ≫
      (Bicategory.associator e.inv e.hom (Q.map X)).inv) ≫
      Bicategory.whiskerRight e.counit.hom (Q.map X)) ≫
      Bicategory.whiskerLeft (𝟙 (Q.obj a)) (Q.map₂ f)) ≫
      (Bicategory.leftUnitor (Q.map Y)).hom) =
    (((((Bicategory.whiskerLeft e.inv (Bicategory.whiskerLeft (P.map X) γ.symm.hom) ≫
      Bicategory.whiskerLeft e.inv (η.naturality X).hom) ≫
      Bicategory.whiskerLeft e.inv (Bicategory.whiskerRight γ.hom (Q.map X))) ≫
      (Bicategory.associator e.inv e.hom (Q.map X)).inv) ≫
      Bicategory.whiskerRight e.counit.hom (Q.map X)) ≫
      (Bicategory.whiskerLeft (𝟙 (Q.obj a)) (Q.map₂ f) ≫
      (Bicategory.leftUnitor (Q.map Y)).hom)) :=
    Category.assoc _ _ _
  rw [bMig3, Bicategory.leftUnitor_naturality]
  simp only [Category.assoc]

end CategoryTheory.Pseudofunctor.StrongTrans
