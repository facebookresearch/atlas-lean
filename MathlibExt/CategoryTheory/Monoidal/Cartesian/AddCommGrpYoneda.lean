/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# The additive Yoneda presheaf of a commutative additive group object

The Hom groups into an internal commutative additive group form a presheaf of
abelian groups. Its maps are the additive precomposition maps of the additive
Yoneda presheaf.
-/

@[expose] public section

open scoped CategoryTheory.AddMonObj

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (B : C) [AddGrpObj B] [IsCommAddMonObj B]

/-- The presheaf of abelian groups whose value on `op X` is the group of maps `X ⟶ B`
and whose action on morphisms is precomposition. -/
def yonedaAddCommGrpObj : Cᵒᵖ ⥤ AddCommGrpCat.{v} where
  obj X := AddCommGrpCat.of (X.unop ⟶ B)
  map f := AddCommGrpCat.ofHom ((yonedaAddGrpObj B).map f).hom
  map_id _ := AddCommGrpCat.ext (fun c ↦ Category.id_comp c)
  map_comp f g := AddCommGrpCat.ext (fun c ↦ Category.assoc g.unop f.unop c)

/-- The additive Yoneda action on a morphism of opposite objects precomposes with
its unop. -/
@[simp] theorem yonedaAddCommGrpObj_map_apply {X Y : Cᵒᵖ} (f : X ⟶ Y) (c : X.unop ⟶ B) :
    (yonedaAddCommGrpObj B).map f c = f.unop ≫ c := rfl

end CategoryTheory
