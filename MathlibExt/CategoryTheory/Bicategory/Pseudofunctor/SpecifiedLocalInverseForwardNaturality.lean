/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.SpecifiedLocalInverseReflection

@[expose] public section

/-!
# Original forward compositor naturality at specified inverse objects

The forward maps are the original pseudofunctor Hom functors, retyped
only by the actual object section. Its compositor naturality therefore
retains the original left/right cells and all native comparison maps.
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

private theorem reindexed_comp_left (P : B ⥤ᵖ C)
    {a b c : B} {a' b' c' : C} (ha : P.obj a = a') (hb : P.obj b = b') (hc : P.obj c = c')
    {f f' : a ⟶ b} (α : f ⟶ f') (g : b ⟶ c) :
    (Pseudofunctor.homReindex ha hc).map (P.map₂ (α ▷ g)) ≫
      ((Pseudofunctor.homReindex ha hc).mapIso (P.mapComp f' g) ≪≫
        reindexComp ha hb hc (P.map f') (P.map g)).hom =
    ((Pseudofunctor.homReindex ha hc).mapIso (P.mapComp f g) ≪≫
        reindexComp ha hb hc (P.map f) (P.map g)).hom ≫
      (Pseudofunctor.homReindex ha hb).map (P.map₂ α) ▷
        (Pseudofunctor.homReindex hb hc).obj (P.map g) := by
  cases ha
  cases hb
  cases hc
  dsimp only [Pseudofunctor.homReindex, Functor.id_map, Functor.id_obj, Functor.mapIso,
    reindexComp, Iso.trans_hom, Iso.refl_hom]
  simp only [Category.comp_id]
  rw [P.map₂_whisker_right]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Naturality of the SAME original reindexed forward compositor in its original left factor. -/
theorem forwardComp_naturality_left {a b c : C} {f f' : D.obj a ⟶ D.obj b}
    (α : f ⟶ f') (g : D.obj b ⟶ D.obj c) :
    (D.forward a c).map (α ▷ g) ≫ (D.forwardComp f' g).hom =
      (D.forwardComp f g).hom ≫ (D.forward a b).map α ▷ (D.forward b c).obj g :=
  reindexed_comp_left F (D.obj_section a) (D.obj_section b) (D.obj_section c) α g

private theorem reindexed_comp_right (P : B ⥤ᵖ C)
    {a b c : B} {a' b' c' : C} (ha : P.obj a = a') (hb : P.obj b = b') (hc : P.obj c = c')
    (f : a ⟶ b) {g g' : b ⟶ c} (α : g ⟶ g') :
    (Pseudofunctor.homReindex ha hc).map (P.map₂ (f ◁ α)) ≫
      ((Pseudofunctor.homReindex ha hc).mapIso (P.mapComp f g') ≪≫
        reindexComp ha hb hc (P.map f) (P.map g')).hom =
    ((Pseudofunctor.homReindex ha hc).mapIso (P.mapComp f g) ≪≫
        reindexComp ha hb hc (P.map f) (P.map g)).hom ≫
      (Pseudofunctor.homReindex ha hb).obj (P.map f) ◁
        (Pseudofunctor.homReindex hb hc).map (P.map₂ α) := by
  cases ha
  cases hb
  cases hc
  dsimp only [Pseudofunctor.homReindex, Functor.id_map, Functor.id_obj, Functor.mapIso,
    reindexComp, Iso.trans_hom, Iso.refl_hom]
  simp only [Category.comp_id]
  rw [P.map₂_whisker_left]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The SAME original reindexed forward compositor retains native right-factor naturality. -/
theorem forwardComp_naturality_right {a b c : C} (f : D.obj a ⟶ D.obj b)
    {g g' : D.obj b ⟶ D.obj c} (α : g ⟶ g') :
    (D.forward a c).map (f ◁ α) ≫ (D.forwardComp f g').hom =
      (D.forwardComp f g).hom ≫ (D.forward a b).obj f ◁ (D.forward b c).map α :=
  reindexed_comp_right F (D.obj_section a) (D.obj_section b) (D.obj_section c) f α

end CategoryTheory.Pseudofunctor.SpecifiedLocalInverse
