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

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Basic
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.App

/-!
# Neutral composition unitors for the pseudofunctor bicategory

For pseudofunctors `F : A ⥤ᵖ B`, the left and right unitors of the bicategory
`Pseudo B C` are adjoint equivalences

* `compIdCompEquiv F : (Pseudofunctor.id A).comp F ≌ F`
* `compCompIdEquiv F : F.comp (Pseudofunctor.id B) ≌ F`

The forward and inverse strong transformations are the identity on objects,
with naturality component `ρ_ ≪≫ (λ_)⁻¹`.  The componentwise equalities
`((id.comp F).mapId a) = F.mapId a` and similarly for `mapComp` are proved by
`ext` using `map₂_id`.

These are the honest unitors needed for the identity tritransformation
`TritransData.id` and for the bicategory of bicategories `Bicat`, preserving
the `ρ` followed by `λ⁻¹` orientation and the `mkOfAdjointifyCounit` packaging.

## Main definitions

* `Pseudofunctor.compIdCompHom`
* `Pseudofunctor.compIdCompInv`
* `Pseudofunctor.compIdCompEquiv`
* `Pseudofunctor.compCompIdHom`
* `Pseudofunctor.compCompIdInv`
* `Pseudofunctor.compCompIdEquiv`

## Simp lemmas

`@[simps]` generates `*_app` projections.  Additional `@[simp]` lemmas expose
the `Equivalence` fields definitionally.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor

open scoped Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]

namespace Pseudofunctor

variable (F : A ⥤ᵖ B)

/-! ### Left unitor: `(id A).comp F ≌ F` -/

private lemma idComp_mapId_eq (a : A) :
    ((Pseudofunctor.id A).comp F).mapId a = F.mapId a := by
  ext
  exact Eq.trans (congrArg (· ≫ (F.mapId a).hom) (F.map₂_id (𝟙 a))) (Category.id_comp _)

private lemma idComp_mapComp_eq {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    ((Pseudofunctor.id A).comp F).mapComp f g = F.mapComp f g := by
  ext
  exact Eq.trans (congrArg (· ≫ (F.mapComp f g).hom) (F.map₂_id (f ≫ g))) (Category.id_comp _)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Left unitor forward strong transformation `(id A).comp F ⟶ F`. -/
@[simps]
def compIdCompHom : (Pseudofunctor.id A).comp F ⟶ F where
  app a := 𝟙 (F.obj a)
  naturality f := ρ_ (F.map f) ≪≫ (λ_ (F.map f)).symm
  naturality_id a := by rw [idComp_mapId_eq F a]; simp
  naturality_comp f g := by rw [idComp_mapComp_eq F f g]; simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Left unitor inverse strong transformation `F ⟶ (id A).comp F`. -/
@[simps]
def compIdCompInv : F ⟶ (Pseudofunctor.id A).comp F where
  app a := 𝟙 (F.obj a)
  naturality f := ρ_ (F.map f) ≪≫ (λ_ (F.map f)).symm
  naturality_id a := by rw [idComp_mapId_eq F a]; simp
  naturality_comp f g := by rw [idComp_mapComp_eq F f g]; simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Left unitor as adjoint equivalence in the functor bicategory. -/
def compIdCompEquiv : ((Pseudofunctor.id A).comp F) ≌ F :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (show 𝟙 ((Pseudofunctor.id A).comp F) ≅ compIdCompHom F ≫ compIdCompInv F from
      StrongTrans.isoMk (fun a => (ρ_ (𝟙 (F.obj a))).symm)
        (by intros a b f
            dsimp [Pseudofunctor.comp, Pseudofunctor.id,
              compIdCompHom_app, compIdCompHom_naturality,
              compIdCompInv_app, compIdCompInv_naturality]
            simp only [whiskerLeft_rightUnitor_inv, whiskerRight_id, Category.assoc,
              whiskerLeft_comp, whiskerLeft_rightUnitor, id_whiskerLeft,
              Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.cancel_iso_hom_left,
              Iso.cancel_iso_inv_left]
            bicategory))
    (show compIdCompInv F ≫ compIdCompHom F ≅ 𝟙 F from
      StrongTrans.isoMk (fun a => ρ_ (𝟙 (F.obj a)))
        (by intros a b f
            dsimp [Pseudofunctor.comp, Pseudofunctor.id,
              compIdCompHom_app, compIdCompHom_naturality,
              compIdCompInv_app, compIdCompInv_naturality]
            simp only [whiskerLeft_rightUnitor, Category.assoc, whiskerRight_id,
              whiskerLeft_comp, id_whiskerLeft, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
              triangle_assoc_comp_right, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id]))

@[simp] lemma compIdCompEquiv_hom : (compIdCompEquiv F).hom = compIdCompHom F := rfl
@[simp] lemma compIdCompEquiv_inv : (compIdCompEquiv F).inv = compIdCompInv F := rfl
@[simp, nolint simpNF] lemma compIdCompEquiv_hom_app (a : A) :
    (compIdCompEquiv F).hom.app a = 𝟙 (F.obj a) := rfl
@[simp, nolint simpNF] lemma compIdCompEquiv_inv_app (a : A) :
    (compIdCompEquiv F).inv.app a = 𝟙 (F.obj a) := rfl

/-! ### Right unitor: `F.comp (id B) ≌ F` -/

private lemma compId_mapId_eq (a : A) :
    (F.comp (Pseudofunctor.id B)).mapId a = F.mapId a := by
  ext; exact Category.comp_id _

private lemma compId_mapComp_eq {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    (F.comp (Pseudofunctor.id B)).mapComp f g = F.mapComp f g := by
  ext; exact Category.comp_id _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Right unitor forward strong transformation `F.comp (id B) ⟶ F`. -/
@[simps]
def compCompIdHom : F.comp (Pseudofunctor.id B) ⟶ F where
  app a := 𝟙 (F.obj a)
  naturality f := ρ_ (F.map f) ≪≫ (λ_ (F.map f)).symm
  naturality_id a := by rw [compId_mapId_eq F a]; simp
  naturality_comp f g := by rw [compId_mapComp_eq F f g]; simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Right unitor inverse strong transformation `F ⟶ F.comp (id B)`. -/
@[simps]
def compCompIdInv : F ⟶ F.comp (Pseudofunctor.id B) where
  app a := 𝟙 (F.obj a)
  naturality f := ρ_ (F.map f) ≪≫ (λ_ (F.map f)).symm
  naturality_id a := by rw [compId_mapId_eq F a]; simp
  naturality_comp f g := by rw [compId_mapComp_eq F f g]; simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Right unitor as adjoint equivalence. -/
def compCompIdEquiv : (F.comp (Pseudofunctor.id B)) ≌ F :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (show 𝟙 (F.comp (Pseudofunctor.id B)) ≅ compCompIdHom F ≫ compCompIdInv F from
      StrongTrans.isoMk (fun a => (ρ_ (𝟙 (F.obj a))).symm)
        (by intros a b f
            dsimp [Pseudofunctor.comp, Pseudofunctor.id,
              compCompIdHom_app, compCompIdHom_naturality,
              compCompIdInv_app, compCompIdInv_naturality]
            simp only [whiskerLeft_rightUnitor_inv, whiskerRight_id, Category.assoc,
              whiskerLeft_comp, whiskerLeft_rightUnitor, id_whiskerLeft,
              Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.cancel_iso_hom_left,
              Iso.cancel_iso_inv_left]
            bicategory))
    (show compCompIdInv F ≫ compCompIdHom F ≅ 𝟙 F from
      StrongTrans.isoMk (fun a => ρ_ (𝟙 (F.obj a)))
        (by intros a b f
            dsimp [Pseudofunctor.comp, Pseudofunctor.id,
              compCompIdHom_app, compCompIdHom_naturality,
              compCompIdInv_app, compCompIdInv_naturality]
            simp only [whiskerLeft_rightUnitor, Category.assoc, whiskerRight_id,
              whiskerLeft_comp, id_whiskerLeft, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
              triangle_assoc_comp_right, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id]))

@[simp] lemma compCompIdEquiv_hom : (compCompIdEquiv F).hom = compCompIdHom F := rfl
@[simp] lemma compCompIdEquiv_inv : (compCompIdEquiv F).inv = compCompIdInv F := rfl
@[simp, nolint simpNF] lemma compCompIdEquiv_hom_app (a : A) :
    (compCompIdEquiv F).hom.app a = 𝟙 (F.obj a) := rfl
@[simp, nolint simpNF] lemma compCompIdEquiv_inv_app (a : A) :
    (compCompIdEquiv F).inv.app a = 𝟙 (F.obj a) := rfl

end Pseudofunctor

end CategoryTheory
