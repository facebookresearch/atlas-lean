/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Author: @toskua
/-
Adapted from `SyntheticGeometry/Topos/SheafLocallyCartesianClosed.lean`
(Apache License 2.0): the slice equivalence is separated from the sheaf application.
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Equivalences between slices

An equivalence of categories induces an equivalence between the slices over corresponding
objects. Object and morphism universes of the two categories are independent.
-/

@[expose] public section

namespace CategoryTheory.Equivalence

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

/-- An equivalence induces an equivalence from the slice over the inverse image of `X` to the
slice over `X`. -/
noncomputable def over (e : C ≌ D) (X : D) : Over (e.inverse.obj X) ≌ Over X :=
  (Functor.asEquivalence (Over.post (X := e.inverse.obj X) e.functor)).trans
    (Over.mapIso (e.counitIso.app X))

/-- The induced slice equivalence sends the domain of a slice object through the original
equivalence. -/
@[simp]
theorem over_functor_obj_left (e : C ≌ D) (X : D) (Y : Over (e.inverse.obj X)) :
    ((e.over X).functor.obj Y).left = e.functor.obj Y.left := rfl

/-- Its structure map is postcomposition with the counit at the base. -/
@[simp]
theorem over_functor_obj_hom (e : C ≌ D) (X : D) (Y : Over (e.inverse.obj X)) :
    ((e.over X).functor.obj Y).hom = e.functor.map Y.hom ≫ (e.counitIso.app X).hom :=
  rfl

/-- Its action on morphisms is the action of the original equivalence on domains. -/
@[simp]
theorem over_functor_map_left (e : C ≌ D) (X : D) {Y Z : Over (e.inverse.obj X)}
    (f : Y ⟶ Z) :
    ((e.over X).functor.map f).left = e.functor.map f.left := rfl

end CategoryTheory.Equivalence
