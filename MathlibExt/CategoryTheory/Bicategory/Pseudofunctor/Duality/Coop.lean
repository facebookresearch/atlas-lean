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
public import MathlibExt.CategoryTheory.Bicategory.Duality.Coop
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Basic

/-!
# The `coop` dual of a pseudofunctor

Constructs `F.coop : Coop A ⥤ᵖ Coop D` from a pseudofunctor `F : A ⥤ᵖ D`
by reversing 1-cells and 2-cells. Constraint isos are inverted and their
arguments are reversed.

## Main definitions

* `Pseudofunctor.coop` – `coop` dual.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]

open Pseudofunctor.Dual

/-- `F.coop : Coop A ⥤ᵖ Coop D`, the 1-cell and 2-cell dual of a pseudofunctor. -/
@[simps! obj map]
def coop (F : A ⥤ᵖ D) : Coop A ⥤ᵖ Coop D where
  obj a := Coop.of (F.obj (Coop.unob a))
  map f := F.map (Coop.toB f)
  map₂ η := F.map₂ η
  map₂_id f := F.map₂_id _
  map₂_comp η θ := F.map₂_comp _ _
  mapId a :=
    { hom := (F.mapId (Coop.unob a)).inv
      inv := (F.mapId (Coop.unob a)).hom
      hom_inv_id := (F.mapId (Coop.unob a)).hom_inv_id
      inv_hom_id := (F.mapId (Coop.unob a)).inv_hom_id }
  mapComp f g :=
    { hom := (F.mapComp (Coop.toB g) (Coop.toB f)).inv
      inv := (F.mapComp (Coop.toB g) (Coop.toB f)).hom
      hom_inv_id := (F.mapComp (Coop.toB g) (Coop.toB f)).hom_inv_id
      inv_hom_id := (F.mapComp (Coop.toB g) (Coop.toB f)).inv_hom_id }
  map₂_whisker_left := by
    intros
    exact wr_lb F _ _
  map₂_whisker_right := by
    intros
    exact wl_lb F _ _
  map₂_associator := by
    intros
    exact assoc_hom_lb F _ _ _
  map₂_left_unitor := by
    intros
    exact rUnit_inv_lb F _
  map₂_right_unitor := by
    intros
    exact lUnit_inv_lb F _

end Pseudofunctor

end CategoryTheory
