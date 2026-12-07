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

public import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The 2-cell dual bicategory `Co B`

This file constructs `Co B`, the bicategory with the same objects and 1-cells
as `B` but with 2-cells reversed, corresponding to the 2-cell dual noted as
`Cᶜᵒ` in `Mathlib/CategoryTheory/Bicategory/Opposites.lean`.

The construction parallels the 1-cell dual `Bᵒᵖ` in Mathlib with opposite variance.
The hom-type `CoHom` is a plain `def` (semireducible): opaque to typeclass search,
so the new `homCategory` avoids a diamond with `B`'s `homCategory`, but transparent
to `rfl`, giving definitional equalities for structural components.

## Main definitions
* `CategoryTheory.Co` – the type synonym for the 2-cell dual.
* `CategoryTheory.Co.bicategory` – the `Bicategory` instance on `Co B`.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory

universe w v u

/-! ### The type synonym -/

/-- `Co B` is `B` with the direction of 2-cells reversed.  Objects and 1-cells are unchanged. -/
def Co : Type u → Type u
  | B => B

namespace Co

variable {B : Type u}

/-- View an object of `B` as an object of `Co B`. -/
@[reducible] def of (a : B) : Co B := a

/-- View an object of `Co B` as an object of `B`. -/
@[reducible] def unob (a : Co B) : B := a

section BicategoryCo

variable [Bicategory.{w, v} B]

/-- 1-cells of `Co B`.  A plain `def` for diamond avoidance with `rfl` transparency. -/
def CoHom (a b : Co B) : Type v :=
  @Quiver.Hom B Bicategory.toCategoryStruct.toQuiver (unob a) (unob b)

/-- Coercion of a 1-cell in `Co B` to a 1-cell in `B`. -/
@[reducible] def toB {a b : Co B} (f : CoHom a b) :
    @Quiver.Hom B Bicategory.toCategoryStruct.toQuiver (unob a) (unob b) :=
  f

instance categoryStruct : CategoryStruct.{v} (Co B) where
  Hom a b := CoHom a b
  id a := 𝟙 (unob a)
  comp f g := (toB f ≫ toB g : _)

/-- The hom-category of `Co B` has reversed 2-cells. -/
instance homCategory (a b : Co B) : Category.{w} (a ⟶ b) where
  Hom f g := toB g ⟶ toB f
  id f := 𝟙 (toB f)
  comp η θ := θ ≫ η
  id_comp _ := Category.comp_id _
  comp_id _ := Category.id_comp _
  assoc _ _ _ := (Category.assoc _ _ _).symm

/-- The whisker-associativity equation in the shape imposed by `Co`'s reversed vertical
composition.  This is `Bicategory.whisker_assoc_symm` left-bracketed; keeping it as a
separate lemma allows `exact` use in the `bicategory` instance where the goal is defeq
but not syntactically equal. Private since it is only used for instance construction. -/
private theorem whisker_assoc_co {a b c d : B} (f : a ⟶ b) {g g' : b ⟶ c} (η : g' ⟶ g)
    (h : c ⟶ d) :
    (f ◁ η) ▷ h = ((α_ f g' h).hom ≫ f ◁ η ▷ h) ≫ (α_ f g h).inv := by
  simp [Bicategory.whisker_assoc]

instance bicategory : Bicategory.{w, v} (Co B) where
  homCategory := homCategory
  whiskerLeft f _ _ η := toB f ◁ η
  whiskerRight η h := η ▷ toB h
  associator f g h :=
    { hom := (α_ (toB f) (toB g) (toB h)).inv
      inv := (α_ (toB f) (toB g) (toB h)).hom
      hom_inv_id := (α_ (toB f) (toB g) (toB h)).hom_inv_id
      inv_hom_id := (α_ (toB f) (toB g) (toB h)).inv_hom_id }
  leftUnitor f :=
    { hom := (λ_ (toB f)).inv
      inv := (λ_ (toB f)).hom
      hom_inv_id := (λ_ (toB f)).hom_inv_id
      inv_hom_id := (λ_ (toB f)).inv_hom_id }
  rightUnitor f :=
    { hom := (ρ_ (toB f)).inv
      inv := (ρ_ (toB f)).hom
      hom_inv_id := (ρ_ (toB f)).hom_inv_id
      inv_hom_id := (ρ_ (toB f)).inv_hom_id }
  whiskerLeft_id := by
    intros
    apply Bicategory.whiskerLeft_id
  whiskerLeft_comp := by
    intros
    apply Bicategory.whiskerLeft_comp
  id_whiskerLeft := by
    intros
    simp only [← Category.assoc]
    apply Bicategory.id_whiskerLeft
  comp_whiskerLeft := by
    intros
    simp only [← Category.assoc]
    apply Bicategory.comp_whiskerLeft
  id_whiskerRight := by
    intros
    apply Bicategory.id_whiskerRight
  comp_whiskerRight := by
    intros
    apply Bicategory.comp_whiskerRight
  whiskerRight_id := by
    intros
    simp only [← Category.assoc]
    apply Bicategory.whiskerRight_id
  whiskerRight_comp := by
    intros
    simp only [← Category.assoc]
    apply Bicategory.whiskerRight_comp
  whisker_assoc := by
    intros
    exact whisker_assoc_co _ _ _
  whisker_exchange := by
    intros
    exact (Bicategory.whisker_exchange _ _).symm
  pentagon := by
    intros
    simp only [← Category.assoc]
    apply Bicategory.pentagon_inv
  triangle := by
    intros
    exact Bicategory.triangle_assoc_comp_left_inv _ _

end BicategoryCo

end Co

end CategoryTheory
