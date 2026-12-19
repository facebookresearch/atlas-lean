/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import Mathlib.CategoryTheory.Monoidal.Mod

/-! Module isomorphisms with the given underlying arrows. -/

@[expose] public section
set_option autoImplicit false
universe u₄ v₄
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.MonObj
namespace CategoryTheory

/-- An isomorphism between bundled internal modules from an isomorphism of their underlying
objects whose forward map is a module morphism. -/
public abbrev _root_.CategoryTheory.Mod.isoOfUnderlyingIso
    {V : Type u₄} [Category.{v₄} V] [MonoidalCategory V]
    {A : V} [MonObj A] {P Q : Mod V A} (e : P.X ≅ Q.X)
    (h : ModObj.smul (M := A) (X := P.X) ≫ e.hom =
      (A ◁ e.hom) ≫ ModObj.smul (M := A) (X := Q.X)) : P ≅ Q := by
  letI : IsModHom A e.hom := ⟨h⟩
  exact
    { hom := ⟨e.hom⟩
      inv := ⟨e.inv⟩
      hom_inv_id := by
        apply Mod.hom_ext
        exact e.hom_inv_id
      inv_hom_id := by
        apply Mod.hom_ext
        exact e.inv_hom_id }

@[simp]
public theorem _root_.CategoryTheory.Mod.isoOfUnderlyingIso_hom_hom
    {V : Type u₄} [Category.{v₄} V] [MonoidalCategory V]
    {A : V} [MonObj A] {P Q : Mod V A} (e : P.X ≅ Q.X)
    (h : ModObj.smul (M := A) (X := P.X) ≫ e.hom =
      (A ◁ e.hom) ≫ ModObj.smul (M := A) (X := Q.X)) :
    ((Mod.isoOfUnderlyingIso e h).hom).hom = e.hom :=
  rfl

@[simp]
public theorem _root_.CategoryTheory.Mod.isoOfUnderlyingIso_inv_hom
    {V : Type u₄} [Category.{v₄} V] [MonoidalCategory V]
    {A : V} [MonObj A] {P Q : Mod V A} (e : P.X ≅ Q.X)
    (h : ModObj.smul (M := A) (X := P.X) ≫ e.hom =
      (A ◁ e.hom) ≫ ModObj.smul (M := A) (X := Q.X)) :
    ((Mod.isoOfUnderlyingIso e h).inv).hom = e.inv :=
  rfl


end CategoryTheory
