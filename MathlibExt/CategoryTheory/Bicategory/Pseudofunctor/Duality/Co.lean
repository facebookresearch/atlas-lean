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

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import MathlibExt.CategoryTheory.Bicategory.Duality.Co
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Basic

/-!
# The 2-cell dual of a pseudofunctor

Constructs `F.co : Co A ⥤ᵖ Co D` from a pseudofunctor `F : A ⥤ᵖ D`
by reversing 2-cells. Constraint isos are inverted.

## Main definitions

* `Pseudofunctor.co` – 2-cell dual.
* `co_map₂`, `co_mapId`, `co_mapComp` – rfl component lemmas.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]

open Pseudofunctor.Dual

/-- `F.co : Co A ⥤ᵖ Co D`, the 2-cell dual of a pseudofunctor. -/
@[simps! obj map]
def co (F : A ⥤ᵖ D) : Co A ⥤ᵖ Co D where
  obj a := Co.of (F.obj (Co.unob a))
  map f := F.map (Co.toB f)
  map₂ η := F.map₂ η
  map₂_id f := F.map₂_id _
  map₂_comp η θ := F.map₂_comp _ _
  mapId a :=
    { hom := (F.mapId (Co.unob a)).inv
      inv := (F.mapId (Co.unob a)).hom
      hom_inv_id := (F.mapId (Co.unob a)).hom_inv_id
      inv_hom_id := (F.mapId (Co.unob a)).inv_hom_id }
  mapComp f g :=
    { hom := (F.mapComp (Co.toB f) (Co.toB g)).inv
      inv := (F.mapComp (Co.toB f) (Co.toB g)).hom
      hom_inv_id := (F.mapComp (Co.toB f) (Co.toB g)).hom_inv_id
      inv_hom_id := (F.mapComp (Co.toB f) (Co.toB g)).inv_hom_id }
  map₂_whisker_left := by
    intros
    exact wl_lb F _ _
  map₂_whisker_right := by
    intros
    exact wr_lb F _ _
  map₂_associator := by
    intros
    exact assoc_inv_lb F _ _ _
  map₂_left_unitor := by
    intros
    exact lUnit_inv_lb F _
  map₂_right_unitor := by
    intros
    exact rUnit_inv_lb F _

@[simp]
theorem co_map₂ (F : A ⥤ᵖ D) {a b : Co A} {f g : a ⟶ b} (η : f ⟶ g) :
    (F.co.map₂ η) = F.map₂ η :=
  rfl

@[simp]
theorem co_mapId (F : A ⥤ᵖ D) (a : Co A) :
    F.co.mapId a =
      { hom := (F.mapId (Co.unob a)).inv
        inv := (F.mapId (Co.unob a)).hom
        hom_inv_id := (F.mapId (Co.unob a)).hom_inv_id
        inv_hom_id := (F.mapId (Co.unob a)).inv_hom_id } :=
  rfl

@[simp]
theorem co_mapComp (F : A ⥤ᵖ D) {a b c : Co A} (f : a ⟶ b) (g : b ⟶ c) :
    F.co.mapComp f g =
      { hom := (F.mapComp (Co.toB f) (Co.toB g)).inv
        inv := (F.mapComp (Co.toB f) (Co.toB g)).hom
        hom_inv_id := (F.mapComp (Co.toB f) (Co.toB g)).hom_inv_id
        inv_hom_id := (F.mapComp (Co.toB f) (Co.toB g)).inv_hom_id } :=
  rfl

end Pseudofunctor

end CategoryTheory
