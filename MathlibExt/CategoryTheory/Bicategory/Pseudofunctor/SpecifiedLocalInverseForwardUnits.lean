/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.SpecifiedLocalInverseForwardNaturality

@[expose] public section

/-!
# Actual original forward unit laws after object-section reindexing

The original pseudofunctor's left and right unit equations retain
every native unitor and compositor after only the specified object
equalities. These are derived equalities, not supplied inverse laws.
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

private theorem reindexed_left_unit (P : B ⥤ᵖ C) {a b : B} {a' b' : C}
    (ha : P.obj a = a') (hb : P.obj b = b') (f : a ⟶ b) :
    (Pseudofunctor.homReindex ha hb).map (P.map₂ (λ_ f).hom) =
      ((Pseudofunctor.homReindex ha hb).mapIso (P.mapComp (𝟙 a) f) ≪≫
        reindexComp ha ha hb (P.map (𝟙 a)) (P.map f)).hom ≫
      ((Pseudofunctor.homReindex ha ha).mapIso (P.mapId a) ≪≫ reindexId ha).hom ▷
        (Pseudofunctor.homReindex ha hb).obj (P.map f) ≫
      (λ_ ((Pseudofunctor.homReindex ha hb).obj (P.map f))).hom := by
  cases ha
  cases hb
  dsimp only [Pseudofunctor.homReindex, Functor.id_obj, Functor.id_map, Functor.mapIso,
    reindexComp, reindexId, Iso.trans_hom, Iso.refl_hom]
  simpa only [Category.comp_id] using P.map₂_left_unitor f

/-- The SAME reindexed original forward left-unitor law retains its exact comparison maps. -/
theorem forward_left_unit {a b : C} (f : D.obj a ⟶ D.obj b) :
    (D.forward a b).map (λ_ f).hom =
      (D.forwardComp (𝟙 (D.obj a)) f).hom ≫
        (D.forwardId a).hom ▷ (D.forward a b).obj f ≫ (λ_ ((D.forward a b).obj f)).hom :=
  reindexed_left_unit F (D.obj_section a) (D.obj_section b) f

private theorem reindexed_right_unit (P : B ⥤ᵖ C) {a b : B} {a' b' : C}
    (ha : P.obj a = a') (hb : P.obj b = b') (f : a ⟶ b) :
    (Pseudofunctor.homReindex ha hb).map (P.map₂ (ρ_ f).hom) =
      ((Pseudofunctor.homReindex ha hb).mapIso (P.mapComp f (𝟙 b)) ≪≫
        reindexComp ha hb hb (P.map f) (P.map (𝟙 b))).hom ≫
      (Pseudofunctor.homReindex ha hb).obj (P.map f) ◁
        ((Pseudofunctor.homReindex hb hb).mapIso (P.mapId b) ≪≫ reindexId hb).hom ≫
      (ρ_ ((Pseudofunctor.homReindex ha hb).obj (P.map f))).hom := by
  cases ha
  cases hb
  dsimp only [Pseudofunctor.homReindex, Functor.id_obj, Functor.id_map, Functor.mapIso,
    reindexComp, reindexId, Iso.trans_hom, Iso.refl_hom]
  simpa only [Category.comp_id] using P.map₂_right_unitor f

/-- The SAME reindexed original forward right-unit law retains its exact native direction. -/
theorem forward_right_unit {a b : C} (f : D.obj a ⟶ D.obj b) :
    (D.forward a b).map (ρ_ f).hom =
      (D.forwardComp f (𝟙 (D.obj b))).hom ≫
        (D.forward a b).obj f ◁ (D.forwardId b).hom ≫ (ρ_ ((D.forward a b).obj f)).hom :=
  reindexed_right_unit F (D.obj_section a) (D.obj_section b) f

end CategoryTheory.Pseudofunctor.SpecifiedLocalInverse
