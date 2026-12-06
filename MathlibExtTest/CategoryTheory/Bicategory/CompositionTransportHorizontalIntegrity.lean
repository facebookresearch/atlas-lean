/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExtTest.CategoryTheory.Bicategory.CompositionTransportCanonicalIntegrity
import MathlibExtTest.CategoryTheory.Bicategory.Strictification.CoreImportIntegrity
import MathlibExt.CategoryTheory.Bicategory.HorizontalComposition

/-!
The private controls preserve the original binary functor and complete
three-variable associator construction from Formal-Math
3745eb266176a8c0d55f788d203a4e8efe4ea450. The comparison covers entire functors
and natural Isos, including their selected inverse and arbitrary two-cells.
Both actual provider families and their complete importing clients are imported.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace CategoryTheory.Bicategory.CompositionTransport.HorizontalIntegrity
open CategoryTheory CategoryTheory.Bicategory

universe u v w
variable {B : Type u} [Bicategory.{w, v} B]

private def legacyOriginal (a b c : B) : (a ⟶ b) × (b ⟶ c) ⥤ (a ⟶ c) where
  obj f := f.1 ≫ f.2
  map {f g} η := η.1 ▷ f.2 ≫ g.1 ◁ η.2
  map_id f := by simp
  map_comp {f g h} η θ := by
    change (η.1 ≫ θ.1) ▷ f.2 ≫ h.1 ◁ (η.2 ≫ θ.2) =
      (η.1 ▷ f.2 ≫ g.1 ◁ η.2) ≫ (θ.1 ▷ g.2 ≫ h.1 ◁ θ.2)
    simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    have hx := Bicategory.whisker_exchange θ.1 η.2
    simpa only [Category.assoc] using congrArg
      (fun k => η.1 ▷ f.2 ≫ k ≫ h.1 ◁ θ.2) hx.symm

private def legacyOriginalAssociator (a b c d : B) :
    (legacyOriginal a b c).prod (𝟭 (c ⟶ d)) ⋙ legacyOriginal a c d ≅
      CategoryTheory.prod.associator (a ⟶ b) (b ⟶ c) (c ⟶ d) ⋙
        (𝟭 (a ⟶ b)).prod (legacyOriginal b c d) ⋙ legacyOriginal a b d :=
  NatIso.ofComponents (fun f => α_ f.1.1 f.1.2 f.2) (by
    intro f g η
    dsimp only [Functor.comp_map, Functor.prod_map, Functor.id_map, Functor.comp_obj,
      Functor.prod_obj, Functor.id_obj, legacyOriginal, CategoryTheory.prod.associator_obj,
      CategoryTheory.prod.associator_map]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_right, associator_naturality_middle_assoc,
      associator_naturality_left_assoc])

example (a b c : B) :
    CompositionTransport.original a b c = horizontalCompFunctor a b c := by
  apply Functor.hext (fun _ => rfl)
  intro X Y η
  rfl

example (a b c d : B) :
    (CompositionTransport.original a b c).prod (𝟭 (c ⟶ d)) ⋙
        CompositionTransport.original a c d =
      prod.associator (a ⟶ b) (b ⟶ c) (c ⟶ d) ⋙
        horizontalAssocLeftFunctor a b c d := by
  apply Functor.hext (fun _ => rfl)
  intro X Y η
  rfl

example (a b c d : B) :
    prod.associator (a ⟶ b) (b ⟶ c) (c ⟶ d) ⋙
        (𝟭 (a ⟶ b)).prod (CompositionTransport.original b c d) ⋙
          CompositionTransport.original a b d =
      prod.associator (a ⟶ b) (b ⟶ c) (c ⟶ d) ⋙
        horizontalAssocRightFunctor a b c d := by
  apply Functor.hext (fun _ => rfl)
  intro X Y η
  rfl

example (a b c d : B) :
    CompositionTransport.originalAssociator a b c d =
      legacyOriginalAssociator a b c d := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  rfl

example (a b c d : B) :
    (CompositionTransport.originalAssociator a b c d).inv =
      (legacyOriginalAssociator a b c d).inv := by
  apply NatTrans.ext
  funext X
  rfl

example (a b c d : B) (X : ((a ⟶ b) × (b ⟶ c)) × (c ⟶ d)) :
    (CompositionTransport.originalAssociator a b c d).hom.app X =
      (α_ X.1.1 X.1.2 X.2).hom :=
  rfl

example (a b c d : B) (X : ((a ⟶ b) × (b ⟶ c)) × (c ⟶ d)) :
    (CompositionTransport.originalAssociator a b c d).inv.app X =
      (α_ X.1.1 X.1.2 X.2).inv :=
  rfl

end CategoryTheory.Bicategory.CompositionTransport.HorizontalIntegrity

#print axioms CategoryTheory.Bicategory.CompositionTransport.originalAssociator
