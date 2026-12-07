/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Basic
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.App
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Left
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Right.Basic
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Right.Coherence
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransIsoComponentExt
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityStrongComponents
public import MathlibExt.CategoryTheory.Bicategory.HEq
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTrans

/-!
# Whiskering adjoint equivalences of pseudofunctors

Precomposing an adjoint equivalence `G ≌ H` of pseudofunctors by a pseudofunctor
`F` yields an adjoint equivalence `F.comp G ≌ F.comp H`. The construction is
cheap because left whiskering is strictly functorial at the 2- and 3-cell level:
`pfWhiskerLeft_one`, `pfWhiskerLeft_vcomp`, `pfWhiskerLeftMod_id`,
`pfWhiskerLeftMod_comp` are all `rfl`, so the unit and counit transport with no
coherence bookkeeping.

Postcomposing an adjoint equivalence `F ≌ G` by a pseudofunctor `H` yields an
adjoint equivalence `F.comp H ≌ G.comp H`. Right whiskering is pseudofunctorial
at the transformation level via `pfWhiskerRightOne` and `pfWhiskerRightVcomp`,
but strictly functorial at the modification level via `pfWhiskerRightMod_id`
and `pfWhiskerRightMod_comp`, so the unit and counit transport with explicit
iso composition.

## Main definitions

* `CategoryTheory.Pseudofunctor.equivPfWhiskerLeft` — precomposition of a
  bicategorical equivalence by a pseudofunctor.
* `CategoryTheory.Pseudofunctor.equivPfWhiskerRight` — postcomposition of a
  bicategorical equivalence by a pseudofunctor.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor

open scoped Pseudofunctor.StrongTrans

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃
universe w₄ v₄ u₄

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

namespace Pseudofunctor

attribute [local simp] pfWhiskerRight_app pfWhiskerRightMod_app
  pfWhiskerRightVcomp_hom_app pfWhiskerRightVcomp_inv_app
  pfWhiskerRightOne_hom_app pfWhiskerRightOne_inv_app
  StrongTrans.whiskerLeft_as_app StrongTrans.whiskerRight_as_app
  StrongTrans.associator_hom_as_app StrongTrans.leftUnitor_hom_as_app
  StrongTrans.rightUnitor_hom_as_app StrongTrans.homCategory_comp_as_app
  StrongTrans.comp_app comp_obj' comp_map' comp_map₂'
  comp_mapComp_hom_component comp_mapComp_inv_component

/-- Precomposing an adjoint equivalence of pseudofunctors by a pseudofunctor.
This is cheap because `pfWhiskerLeft` is strictly functorial at the 2- and
3-cell level, so the unit and counit transport with no coherence bookkeeping. -/
def equivPfWhiskerLeft (F : A ⥤ᵖ B) {G H : B ⥤ᵖ C}
    (e : Bicategory.Equivalence G H) :
    Bicategory.Equivalence (F.comp G) (F.comp H) where
  hom := pfWhiskerLeft F e.hom
  inv := pfWhiskerLeft F e.inv
  unit :=
    { hom := pfWhiskerLeftMod F e.unit.hom
      inv := pfWhiskerLeftMod F e.unit.inv
      hom_inv_id := congrArg (pfWhiskerLeftMod F) e.unit.hom_inv_id
      inv_hom_id := congrArg (pfWhiskerLeftMod F) e.unit.inv_hom_id }
  counit :=
    { hom := pfWhiskerLeftMod F e.counit.hom
      inv := pfWhiskerLeftMod F e.counit.inv
      hom_inv_id := congrArg (pfWhiskerLeftMod F) e.counit.hom_inv_id
      inv_hom_id := congrArg (pfWhiskerLeftMod F) e.counit.inv_hom_id }
  left_triangle := by
    apply Iso.ext
    ext x
    exact congrArg (fun m => m.as.app (F.obj x)) e.left_triangle_hom

/-- Whiskering an isomorphism of strong transformations on the right by a
pseudofunctor. `pfWhiskerRightMod` is strictly functorial, so the inverse laws
follow by rewriting backward with `pfWhiskerRightMod_comp` and
`pfWhiskerRightMod_id`. -/
def pfWhiskerRightIso {F G : A ⥤ᵖ B} (H : B ⥤ᵖ C) {η θ : F ⟶ G}
    (e : η ≅ θ) : pfWhiskerRight η H ≅ pfWhiskerRight θ H where
  hom := pfWhiskerRightMod H e.hom
  inv := pfWhiskerRightMod H e.inv
  hom_inv_id := by
    rw [← pfWhiskerRightMod_comp, e.hom_inv_id, pfWhiskerRightMod_id]
  inv_hom_id := by
    rw [← pfWhiskerRightMod_comp, e.inv_hom_id, pfWhiskerRightMod_id]

@[simp]
lemma pfWhiskerRightIso_hom {F G : A ⥤ᵖ B} (H : B ⥤ᵖ C) {η θ : F ⟶ G}
    (e : η ≅ θ) :
    (pfWhiskerRightIso H e).hom = pfWhiskerRightMod H e.hom :=
  rfl

@[simp]
lemma pfWhiskerRightIso_inv {F G : A ⥤ᵖ B} (H : B ⥤ᵖ C) {η θ : F ⟶ G}
    (e : η ≅ θ) :
    (pfWhiskerRightIso H e).inv = pfWhiskerRightMod H e.inv :=
  rfl

@[simp]
lemma pfWhiskerRightIso_hom_app {F G : A ⥤ᵖ B} (H : B ⥤ᵖ C) {η θ : F ⟶ G}
    (e : η ≅ θ) (a : A) :
    (pfWhiskerRightIso H e).hom.as.app a = H.map₂ (e.hom.as.app a) :=
  rfl

@[simp]
lemma pfWhiskerRightIso_inv_app {F G : A ⥤ᵖ B} (H : B ⥤ᵖ C) {η θ : F ⟶ G}
    (e : η ≅ θ) (a : A) :
    (pfWhiskerRightIso H e).inv.as.app a = H.map₂ (e.inv.as.app a) :=
  rfl

/-- Postcomposing an adjoint equivalence of pseudofunctors by a pseudofunctor.
Right whiskering is pseudofunctorial at the transformation level, so the unit
and counit use `pfWhiskerRightOne` and `pfWhiskerRightVcomp` to mediate, while
`pfWhiskerRightMod` is strictly functorial at the modification level. -/
def equivPfWhiskerRight {F G : A ⥤ᵖ B} (H : B ⥤ᵖ C)
    (e : Bicategory.Equivalence F G) :
    Bicategory.Equivalence (F.comp H) (G.comp H) where
  hom := pfWhiskerRight e.hom H
  inv := pfWhiskerRight e.inv H
  unit := (pfWhiskerRightOne F H).symm ≪≫ pfWhiskerRightIso H e.unit ≪≫
    pfWhiskerRightVcomp e.hom e.inv H
  counit := (pfWhiskerRightVcomp e.inv e.hom H).symm ≪≫
    pfWhiskerRightIso H e.counit ≪≫ pfWhiskerRightOne G H
  left_triangle := by
    apply Iso.ext
    ext a
    let adj := H.mapAdjunction (Bicategory.Equivalence.appEquiv e a).toAdjunction
    let f := H.map (e.hom.app a)
    change leftZigzag adj.unit adj.counit = (λ_ f).hom ≫ (ρ_ f).inv
    exact adj.left_triangle

@[simp] lemma equivPfWhiskerRight_hom {F G : A ⥤ᵖ B} (H : B ⥤ᵖ C)
    (e : Bicategory.Equivalence F G) :
    (equivPfWhiskerRight H e).hom = pfWhiskerRight e.hom H := rfl

@[simp] lemma equivPfWhiskerRight_inv {F G : A ⥤ᵖ B} (H : B ⥤ᵖ C)
    (e : Bicategory.Equivalence F G) :
    (equivPfWhiskerRight H e).inv = pfWhiskerRight e.inv H := rfl

lemma equivPfWhiskerRight_unit {F G : A ⥤ᵖ B} (H : B ⥤ᵖ C)
    (e : Bicategory.Equivalence F G) :
    (equivPfWhiskerRight H e).unit =
      (pfWhiskerRightOne F H).symm ≪≫ pfWhiskerRightIso H e.unit ≪≫
        pfWhiskerRightVcomp e.hom e.inv H := rfl

lemma equivPfWhiskerRight_counit {F G : A ⥤ᵖ B} (H : B ⥤ᵖ C)
    (e : Bicategory.Equivalence F G) :
    (equivPfWhiskerRight H e).counit =
      (pfWhiskerRightVcomp e.inv e.hom H).symm ≪≫
        pfWhiskerRightIso H e.counit ≪≫ pfWhiskerRightOne G H := rfl

/-- Postcomposition retains the complete equivalence under equal endpoints and whole equivalence records. -/
theorem equivPfWhiskerRight_heq {F₀ F₁ G₀ G₁ : A ⥤ᵖ B}
    (hF : F₀ = F₁) (hG : G₀ = G₁)
    (e : Bicategory.Equivalence F₀ G₀) (f : Bicategory.Equivalence F₁ G₁)
    (he : HEq e f) (Q : B ⥤ᵖ C) :
    HEq (equivPfWhiskerRight Q e) (equivPfWhiskerRight Q f) := by
  cases hF
  cases hG
  cases eq_of_heq he
  rfl

/-- Equal postcomposing pseudofunctors retain the whole selected equivalence and both adjunction caps. -/
theorem equivPfWhiskerRight_functor_heq {F G : A ⥤ᵖ B}
    (e : Bicategory.Equivalence F G) (Q R : B ⥤ᵖ C) (h : Q = R) :
    HEq (equivPfWhiskerRight Q e) (equivPfWhiskerRight R e) := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Two postcompositions retain the whole selected equivalence of the composite pseudofunctor. -/
theorem equivPfWhiskerRight_comp_heq {D : Type u₄} [Bicategory.{w₄, v₄} D]
    {F G : A ⥤ᵖ B} (e : Bicategory.Equivalence F G) (Q : B ⥤ᵖ C) (T : C ⥤ᵖ D) :
    HEq (equivPfWhiskerRight T (equivPfWhiskerRight Q e))
      (equivPfWhiskerRight (Q.comp T) e) := by
  let hF := Pseudofunctor.comp_assoc F Q T
  let hG := Pseudofunctor.comp_assoc G Q T
  let hh := Pseudofunctor.pfWhiskerRight_comp_pf e.hom (G := Q) (H := T)
  let hi := Pseudofunctor.pfWhiskerRight_comp_pf e.inv (G := Q) (H := T)
  apply Bicategory.Equivalence.heq_of_fields hF hG _ _ hh hi
  · apply Pseudofunctor.StrongTrans.iso_heq_of_component_heq hF hF
      (Pseudofunctor.equalityStrong_heq hF hF rfl rfl) (Bicategory.heq_bicat_comp hF hG hF hh hi)
    intro a
    apply heq_of_eq
    dsimp only [Pseudofunctor.equivPfWhiskerRight, Iso.trans_hom, Iso.symm_hom]
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Iso.trans_hom, Iso.symm_hom,
      Pseudofunctor.pfWhiskerRightIso_hom_app, Pseudofunctor.pfWhiskerRightOne_inv_app,
      Pseudofunctor.pfWhiskerRightVcomp_hom_app, Pseudofunctor.comp_obj', Pseudofunctor.comp_map',
      Pseudofunctor.comp_map₂', Pseudofunctor.comp_mapComp_hom_component]
    simp only [PrelaxFunctor.map₂_comp, Category.assoc]
    change (T.mapId (Q.obj (F.obj a))).inv ≫ T.map₂ (Q.mapId (F.obj a)).inv ≫
      T.map₂ (Q.map₂ (e.unit.hom.as.app a)) ≫ T.map₂ (Q.mapComp (e.hom.app a) (e.inv.app a)).hom ≫
      (T.mapComp (Q.map (e.hom.app a)) (Q.map (e.inv.app a))).hom =
      ((T.mapId (Q.obj (F.obj a))).inv ≫ T.map₂ (Q.mapId (F.obj a)).inv) ≫
      T.map₂ (Q.map₂ (e.unit.hom.as.app a)) ≫ T.map₂ (Q.mapComp (e.hom.app a) (e.inv.app a)).hom ≫
      (T.mapComp (Q.map (e.hom.app a)) (Q.map (e.inv.app a))).hom
    simp only [Category.assoc]
  · apply Pseudofunctor.StrongTrans.iso_heq_of_component_heq hG hG
      (Bicategory.heq_bicat_comp hG hF hG hi hh) (Pseudofunctor.equalityStrong_heq hG hG rfl rfl)
    intro a
    apply heq_of_eq
    dsimp only [Pseudofunctor.equivPfWhiskerRight, Iso.trans_hom, Iso.symm_hom]
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Iso.trans_hom, Iso.symm_hom,
      Pseudofunctor.pfWhiskerRightIso_hom_app, Pseudofunctor.pfWhiskerRightOne_hom_app,
      Pseudofunctor.pfWhiskerRightVcomp_inv_app, Pseudofunctor.comp_obj', Pseudofunctor.comp_map',
      Pseudofunctor.comp_map₂', Pseudofunctor.comp_mapComp_inv_component]
    simp only [PrelaxFunctor.map₂_comp, Category.assoc]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The two orders of whole whiskering retain both selected equivalence fields and both adjunction caps. -/
theorem equivPfWhiskerRight_pfWhiskerLeft_heq {D : Type u₄} [Bicategory.{w₄, v₄} D]
    {F G : B ⥤ᵖ C} (e : Bicategory.Equivalence F G) (K : A ⥤ᵖ B) (Q : C ⥤ᵖ D) :
    HEq (equivPfWhiskerRight Q (equivPfWhiskerLeft K e))
      (equivPfWhiskerLeft K (equivPfWhiskerRight Q e)) := by
  let hF := Pseudofunctor.comp_assoc K F Q
  let hG := Pseudofunctor.comp_assoc K G Q
  let hh := Pseudofunctor.pfWhiskerRight_pfWhiskerLeft e.hom (F := K) (H := Q)
  let hi := Pseudofunctor.pfWhiskerRight_pfWhiskerLeft e.inv (F := K) (H := Q)
  apply Bicategory.Equivalence.heq_of_fields hF hG _ _ hh hi
  · apply Pseudofunctor.StrongTrans.iso_heq_of_component_heq hF hF
      (Pseudofunctor.equalityStrong_heq hF hF rfl rfl) (Bicategory.heq_bicat_comp hF hG hF hh hi)
    intro a
    rfl
  · apply Pseudofunctor.StrongTrans.iso_heq_of_component_heq hG hG
      (Bicategory.heq_bicat_comp hG hF hG hi hh) (Pseudofunctor.equalityStrong_heq hG hG rfl rfl)
    intro a
    rfl

end Pseudofunctor

end CategoryTheory
