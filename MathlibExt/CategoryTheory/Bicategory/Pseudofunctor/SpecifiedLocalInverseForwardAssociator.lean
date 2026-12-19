/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.SpecifiedLocalInverseForwardUnits

@[expose] public section

/-!
# Actual original forward associator law after object-section reindexing

The entire original forward associator/compositor equation retains all
four native objects and three supplied one-cells. The endpoint
equalities only retype their Hom categories; no coherence is assumed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uB vB wB uC vC wC

open CategoryTheory
open scoped Bicategory

namespace CategoryTheory.Pseudofunctor.SpecifiedLocalInverse

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {F : B ⥤ᵖ C} (D : F.SpecifiedLocalInverse)

private theorem reindexed_associator (P : B ⥤ᵖ C)
    {a b c d : B} {a' b' c' d' : C}
    (ha : P.obj a = a') (hb : P.obj b = b') (hc : P.obj c = c') (hd : P.obj d = d')
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (Pseudofunctor.homReindex ha hd).map (P.map₂ (α_ f g h).hom) ≫
      ((Pseudofunctor.homReindex ha hd).mapIso (P.mapComp f (g ≫ h)) ≪≫
        reindexComp ha hb hd (P.map f) (P.map (g ≫ h))).hom ≫
      (Pseudofunctor.homReindex ha hb).obj (P.map f) ◁
        ((Pseudofunctor.homReindex hb hd).mapIso (P.mapComp g h) ≪≫
          reindexComp hb hc hd (P.map g) (P.map h)).hom =
    ((Pseudofunctor.homReindex ha hd).mapIso (P.mapComp (f ≫ g) h) ≪≫
        reindexComp ha hc hd (P.map (f ≫ g)) (P.map h)).hom ≫
      ((Pseudofunctor.homReindex ha hc).mapIso (P.mapComp f g) ≪≫
        reindexComp ha hb hc (P.map f) (P.map g)).hom ▷
          (Pseudofunctor.homReindex hc hd).obj (P.map h) ≫
      (α_ ((Pseudofunctor.homReindex ha hb).obj (P.map f))
        ((Pseudofunctor.homReindex hb hc).obj (P.map g))
        ((Pseudofunctor.homReindex hc hd).obj (P.map h))).hom := by
  cases ha
  cases hb
  cases hc
  cases hd
  dsimp only [Pseudofunctor.homReindex, Functor.id_obj, Functor.id_map, Functor.mapIso,
    reindexComp, Iso.trans_hom, Iso.refl_hom]
  simp only [Category.comp_id]
  rw [P.map₂_associator]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hCancel : P.map f ◁ (P.mapComp g h).inv ≫ P.map f ◁ (P.mapComp g h).hom = 𝟙 _ := by
    rw [← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id]
  rw [hCancel, Category.comp_id]

/-- The SAME reindexed original forward compositor has its complete associator law. -/
theorem forward_associator {a b c d : C}
    (f : D.obj a ⟶ D.obj b) (g : D.obj b ⟶ D.obj c) (h : D.obj c ⟶ D.obj d) :
    (D.forward a d).map (α_ f g h).hom ≫
      (D.forwardComp f (g ≫ h)).hom ≫ (D.forward a b).obj f ◁ (D.forwardComp g h).hom =
    (D.forwardComp (f ≫ g) h).hom ≫ (D.forwardComp f g).hom ▷ (D.forward c d).obj h ≫
      (α_ ((D.forward a b).obj f) ((D.forward b c).obj g) ((D.forward c d).obj h)).hom :=
  reindexed_associator F (D.obj_section a) (D.obj_section b) (D.obj_section c) (D.obj_section d) f g h

end CategoryTheory.Pseudofunctor.SpecifiedLocalInverse
