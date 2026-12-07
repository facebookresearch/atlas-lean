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

public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Naturality through given identity and composition input isomorphisms

The native strong transformation and its given pseudofunctors retain their
actual components, map comparisons, selected isomorphisms and full naturality
equations. These operations are defined over arbitrary bicategories, with
independent source and target universes.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe wC vC uC wD vD uD

variable {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]
  {P Q : C ⥤ᵖ D} (τ : P ⟶ Q)

/-- Naturality on an actual source identity comparison gives the full source identity equation. -/
theorem naturality_identityFrame {X : C} {e : X ⟶ X} (I : e ≅ 𝟙 X) :
    (τ.naturality e).hom ≫
        τ.app X ◁ (Q.map₂ I.hom ≫ (Q.mapId X).hom) =
      (P.map₂ I.hom ≫ (P.mapId X).hom) ▷ τ.app X ≫
        (λ_ (τ.app X)).hom ≫ (ρ_ (τ.app X)).inv := by
  simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc]
  rw [← τ.naturality_naturality_assoc I.hom, τ.naturality_id]

/-- Naturality on an actual source compositor gives the full source composition equation. -/
theorem naturality_compositionFrame {X Y Z : C} (p : X ⟶ Y) (q : Y ⟶ Z)
    {e : X ⟶ Z} (K : e ≅ p ≫ q) :
    (τ.naturality e).hom ≫
        τ.app X ◁ (Q.map₂ K.hom ≫ (Q.mapComp p q).hom) =
      (P.map₂ K.hom ≫ (P.mapComp p q).hom) ▷ τ.app Z ≫
        (α_ _ _ _).hom ≫ P.map p ◁ (τ.naturality q).hom ≫
        (α_ _ _ _).inv ≫ (τ.naturality p).hom ▷ Q.map q ≫ (α_ _ _ _).hom := by
  simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc]
  rw [← τ.naturality_naturality_assoc K.hom, τ.naturality_comp]

end CategoryTheory.Pseudofunctor.StrongTrans
