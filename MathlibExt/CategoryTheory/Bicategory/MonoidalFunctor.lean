/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Bicategory.SingleObj
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

@[expose] public section

/-!
# The genuine single-object pseudofunctor of a strong monoidal functor

The original functor acts on every object and every possibly
noninvertible morphism of the monoidal categories. The compositor
and unitor are the inverses of its SAME actual tensor and unit Isos.
All pseudofunctor fields are derived from the monoidal functor laws.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uC vC uD vD

open CategoryTheory.Bicategory

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  {D : Type uD} [Category.{vD} D] [MonoidalCategory D]
  (F : C ⥤ D)

/-- The SAME lax monoidal functor acts as a lax functor on the actual single-object bicategories. -/
def monoidalLaxFunctor [F.LaxMonoidal] : MonoidalSingleObj C ⥤ᴸ MonoidalSingleObj D where
  obj := fun _ => MonoidalSingleObj.star D
  map := fun X => F.obj X
  map₂ := fun f => F.map f
  map₂_id := fun X => F.map_id X
  map₂_comp := fun f g => F.map_comp f g
  mapId := fun _ => LaxMonoidal.ε F
  mapComp := fun X Y => LaxMonoidal.μ F X Y
  mapComp_naturality_left := fun {_a _b _c} {_X _Y} f Z => (LaxMonoidal.μ_natural_left F f Z).symm
  mapComp_naturality_right := fun {_a _b _c} X {_Y _Z} f => (LaxMonoidal.μ_natural_right F X f).symm
  map₂_associator := fun X Y Z => LaxMonoidal.associativity F X Y Z
  map₂_leftUnitor := fun X => (LaxMonoidal.left_unitality_inv F X).symm
  map₂_rightUnitor := fun X => (LaxMonoidal.right_unitality_inv F X).symm

/-- The SAME strong monoidal functor gives a pseudofunctor with its actual unit and tensor comparison Isos. -/
def monoidalPseudofunctor [F.Monoidal] : MonoidalSingleObj C ⥤ᵖ MonoidalSingleObj D :=
  Pseudofunctor.mkOfLax (monoidalLaxFunctor F)
    { mapIdIso := fun _ => (Monoidal.εIso F).symm
      mapCompIso := fun X Y => (Monoidal.μIso F X Y).symm }

/-- The actual object of the source monoidal category is the SAME mapped one-morphism. -/
theorem monoidalPseudofunctor_map [F.Monoidal]
    {a b : MonoidalSingleObj C} (X : a ⟶ b) :
    (monoidalPseudofunctor F).map X = F.obj X := rfl

/-- Every actual source morphism, without invertibility, is the SAME mapped two-morphism. -/
theorem monoidalPseudofunctor_map₂ [F.Monoidal]
    {a b : MonoidalSingleObj C} {X Y : a ⟶ b} (f : X ⟶ Y) :
    (monoidalPseudofunctor F).map₂ f = F.map f := rfl

/-- The actual pseudofunctor unitor is the inverse of the SAME monoidal unit Iso. -/
theorem monoidalPseudofunctor_mapId [F.Monoidal] (a : MonoidalSingleObj C) :
    (monoidalPseudofunctor F).mapId a = (Monoidal.εIso F).symm := rfl

/-- The actual compositor is the inverse of the SAME tensorator Iso, with both inverse triangles retained. -/
theorem monoidalPseudofunctor_mapComp [F.Monoidal]
    {a b c : MonoidalSingleObj C} (X : a ⟶ b) (Y : b ⟶ c) :
    (monoidalPseudofunctor F).mapComp X Y = (Monoidal.μIso F X Y).symm := rfl

end CategoryTheory.Functor
