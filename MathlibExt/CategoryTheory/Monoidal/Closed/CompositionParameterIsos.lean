/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

/-!
# Whole closed composition retains its original parameter isomorphisms

Mathlib's actual closed enrichment and enriched whisker cancellation prove
composition with a changed middle object. The source and target formulas
retain the literal precomposition and functor maps. The category object
and Hom universes are independent.
-/

noncomputable section
universe u v
open CategoryTheory Category MonoidalCategory MonoidalClosed
open scoped MonoidalCategory MonoidalClosed

namespace CategoryTheory.MonoidalClosed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

/-- The actual closed composition cancels the two inverse middle-parameter legs. -/
@[reassoc] theorem composition_middleIso (A B M X : C) (b : B ≅ M) :
    ((ihom A).map b.hom ⊗ₘ (pre b.inv).app X) ≫ MonoidalClosed.comp A M X =
      MonoidalClosed.comp A B X := by
  simpa only [tensorHom_def, enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
    enrichedOrdinaryCategorySelf_eHomWhiskerRight, enrichedCategorySelf_comp,
    enrichedCategorySelf_hom, Category.assoc]
    using eHom_whisker_cancel C (X := A) (Z := X) b

/-- Every actual source map remains in the whole closed composition square. -/
@[reassoc] theorem composition_source {A A' : C} (a : A' ⟶ A) (B X : C) :
    MonoidalClosed.comp A B X ≫ (pre a).app X =
      (pre a).app B ▷ (ihom B).obj X ≫ MonoidalClosed.comp A' B X := by
  simpa only [enrichedOrdinaryCategorySelf_eHomWhiskerRight, enrichedCategorySelf_comp,
    enrichedCategorySelf_hom]
    using eComp_eHomWhiskerRight C a B X

/-- Every actual target map remains in the whole closed composition square. -/
@[reassoc] theorem composition_target (A B : C) {X X' : C} (x : X ⟶ X') :
    MonoidalClosed.comp A B X ≫ (ihom A).map x =
      (ihom A).obj B ◁ (ihom B).map x ≫ MonoidalClosed.comp A B X' := by
  simpa only [enrichedOrdinaryCategorySelf_eHomWhiskerLeft, enrichedCategorySelf_comp,
    enrichedCategorySelf_hom]
    using eComp_eHomWhiskerLeft C A B x

/-- The original inverse middle bridge remains explicit even when the other source is different. -/
@[reassoc] theorem composition_middleBridge (A B M P X : C) (b : B ≅ M) (q : M ⟶ P) :
    ((ihom A).map b.hom ⊗ₘ (pre q).app X) ≫ MonoidalClosed.comp A M X =
      (ihom A).obj B ◁ (pre (b.hom ≫ q)).app X ≫ MonoidalClosed.comp A B X := by
  have hp : (pre (b.hom ≫ q)).app X ≫ (pre b.inv).app X = (pre q).app X := by
    rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id_assoc]
  rw [← hp, tensorHom_def, whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, ← tensorHom_def_assoc, composition_middleIso]

/-- Whole composition with distinct middle source/target parameters retains their actual bridge. -/
@[reassoc] theorem composition_mixedParameterIsos (A B P X A' B' X' : C)
    (a : A ≅ A') (b : B ≅ B') (p : P ≅ B') (x : X ≅ X') :
    (((pre a.inv).app B ≫ (ihom A').map b.hom) ⊗ₘ
        ((pre p.inv).app X ≫ (ihom B').map x.hom)) ≫ MonoidalClosed.comp A' B' X' =
      (ihom A).obj B ◁ (pre (b.hom ≫ p.inv)).app X ≫ MonoidalClosed.comp A B X ≫
        (pre a.inv).app X ≫ (ihom A').map x.hom := by
  rw [tensorHom_def, comp_whiskerRight, whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← composition_target, ← tensorHom_def_assoc, composition_middleBridge_assoc,
    ← whisker_exchange_assoc, ← composition_source_assoc]

end CategoryTheory.MonoidalClosed
