/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportRoutes
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.IconAdjunction

/-!
# Prescribed adjunction data under actual binary inverse changes

The one-morphisms stay original. The unit is postcomposed with the
canonical binary compositor and the counit is precomposed with its inverse.
All finite choice routes preserve these exact data, without adjointification.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Bicategory
namespace CategoryTheory.Bicategory.CompositionTransport
variable {B : Type u} [Bicategory.{w,v} B]

/-- Carry an actual original adjunction through the proved inverse-choice pseudofunctor. -/
def changeAdjunction (d e : Data (B := B)) {a b : Obj d} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Bicategory.Adjunction f g) :
    Bicategory.Adjunction ((compare d e).map f) ((compare d e).map g) :=
  (compare d e).mapAdjunction adj

/-- The specified unit is exactly the original unit followed by the canonical choice compositor. -/
theorem changeAdjunction_unit (d e : Data (B := B)) {a b : Obj d} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Bicategory.Adjunction f g) :
    (changeAdjunction d e adj).unit = adj.unit ≫
      (((d.comparison a.value b.value a.value).app (f,g)).symm ≪≫
        (e.comparison a.value b.value a.value).app (f,g)).hom := by
  change ((compare d e).mapId a).inv ≫ (compare d e).map₂ adj.unit ≫
      ((compare d e).mapComp f g).hom = _
  rw [compare_mapId,compare_map₂,compare_mapComp]
  simp only [Iso.refl_inv]
  exact @Category.id_comp (a.value ⟶ a.value) _ _ _
    (adj.unit ≫ (((d.comparison a.value b.value a.value).app (f,g)).symm ≪≫
      (e.comparison a.value b.value a.value).app (f,g)).hom)

/-- The specified counit is exactly the inverse canonical compositor followed by the original counit. -/
theorem changeAdjunction_counit (d e : Data (B := B)) {a b : Obj d} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Bicategory.Adjunction f g) :
    (changeAdjunction d e adj).counit =
      (((d.comparison b.value a.value b.value).app (g,f)).symm ≪≫
        (e.comparison b.value a.value b.value).app (g,f)).inv ≫ adj.counit := by
  change ((compare d e).mapComp g f).inv ≫ (compare d e).map₂ adj.counit ≫
      ((compare d e).mapId b).hom = _
  rw [compare_mapId,compare_map₂,compare_mapComp]
  simp only [Iso.refl_hom]
  exact congrArg (fun η => (((d.comparison b.value a.value b.value).app (g,f)).symm ≪≫
      (e.comparison b.value a.value b.value).app (g,f)).inv ≫ η)
    (@Category.comp_id (b.value ⟶ b.value) _ _ _ adj.counit)

/-- Successive actual inverse changes agree on both prescribed adjunction maps. -/
theorem changeAdjunction_trans (d e t : Data (B := B)) {a b : Obj d}
    {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    changeAdjunction e t (changeAdjunction d e adj) = changeAdjunction d t adj := by
  apply Bicategory.Adjunction.ext
  · rw [changeAdjunction_unit,changeAdjunction_unit,changeAdjunction_unit]
    change (adj.unit ≫ (((d.comparison a.value b.value a.value).app (f,g)).symm ≪≫
      (e.comparison a.value b.value a.value).app (f,g)).hom) ≫
      (((e.comparison a.value b.value a.value).app (f,g)).symm ≪≫
        (t.comparison a.value b.value a.value).app (f,g)).hom = _
    simp only [Iso.trans_hom,Iso.symm_hom,Iso.app_hom,Iso.app_inv,
      Category.assoc,Iso.hom_inv_id_app_assoc]
  · rw [changeAdjunction_counit,changeAdjunction_counit,changeAdjunction_counit]
    change (((e.comparison b.value a.value b.value).app (g,f)).symm ≪≫
      (t.comparison b.value a.value b.value).app (g,f)).inv ≫
      (((d.comparison b.value a.value b.value).app (g,f)).symm ≪≫
        (e.comparison b.value a.value b.value).app (g,f)).inv ≫ adj.counit = _
    simp only [Iso.trans_inv,Iso.symm_inv,Iso.app_hom,Iso.app_inv,
      Category.assoc,Iso.hom_inv_id_app_assoc]

/-- A finite actual inverse-choice route carries the same prescribed adjunction data. -/
def Route.mapAdjunction {d e : Data (B := B)} (r : Route d e) {a b : Obj d}
    {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    Bicategory.Adjunction (r.toFunctor.map f) (r.toFunctor.map g) :=
  r.toFunctor.mapAdjunction adj

/-- All finite inverse-choice routes give the exact same image adjunction, including its unit and counit. -/
theorem Route.mapAdjunction_independent {d e : Data (B := B)} (r s : Route d e)
    {a b : Obj d} {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    HEq (r.mapAdjunction adj) (s.mapAdjunction adj) := by
  unfold Route.mapAdjunction
  rw [r.toFunctor_eq_compare,s.toFunctor_eq_compare]

/-- The actual canonical icon also preserves the entire prescribed image adjunction. -/
theorem compositionIcon_adjunction (d e t : Data (B := B)) {a b : Obj d}
    {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    ((((fixedComposite d e t).mapAdjunction adj).ofIsoLeft
      (((compositionIcon d e t).homIso a b).app f)).ofIsoRight
        (((compositionIcon d e t).homIso b a).app g).symm) =
      (fixedCompare d t).mapAdjunction adj :=
  (compositionIcon d e t).mapAdjunction_naturality adj

end CategoryTheory.Bicategory.CompositionTransport
