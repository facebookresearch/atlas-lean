/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.CategoryStruct.CompThree

/-!
# Ordinary consumers of the raw category-structure receiver congruences

These consumers use only the two exported theorems
`CategoryTheory.CategoryStruct.comp_HEq_of_receiver_eq` and
`CategoryTheory.CategoryStruct.comp3_HEq_of_receiver_eq`. They assume no
category laws: a bare `CategoryStruct` receiver suffices, and the `Category`
instances below are used only to show that the ordinary `≫` notation lands on
the same raw composition.
-/

open CategoryTheory

universe v u

namespace MathlibExtTest.CategoryTheory.CategoryStruct.OrdinaryReceiverCongrClient

/-- The twofold congruence applies at a single raw receiver. -/
example {C : Type u} {cC : CategoryStruct.{v} C} {X Y Z : C}
    {f : @Quiver.Hom C cC.toQuiver X Y} {g : @Quiver.Hom C cC.toQuiver Y Z} :
    HEq (@CategoryStruct.comp C cC X Y Z f g) (@CategoryStruct.comp C cC X Y Z f g) :=
  CategoryStruct.comp_HEq_of_receiver_eq rfl (HEq.refl cC) (HEq.refl X) (HEq.refl Y)
    (HEq.refl Z) (HEq.refl f) (HEq.refl g)

/-- The twofold congruence passes separate receivers through unchanged. -/
example {C C' : Type u} {cC : CategoryStruct.{v} C} {cC' : CategoryStruct.{v} C'}
    {X Y Z : C} {X' Y' Z' : C'} (hC : C = C') (hStruct : HEq cC cC')
    (hX : HEq X X') (hY : HEq Y Y') (hZ : HEq Z Z')
    {f : @Quiver.Hom C cC.toQuiver X Y} {g : @Quiver.Hom C cC.toQuiver Y Z}
    {f' : @Quiver.Hom C' cC'.toQuiver X' Y'} {g' : @Quiver.Hom C' cC'.toQuiver Y' Z'}
    (hf : HEq f f') (hg : HEq g g') :
    HEq (@CategoryStruct.comp C cC X Y Z f g) (@CategoryStruct.comp C' cC' X' Y' Z' f' g') :=
  CategoryStruct.comp_HEq_of_receiver_eq hC hStruct hX hY hZ hf hg

/-- The threefold congruence applies at a single raw receiver. -/
example {C : Type u} {cC : CategoryStruct.{v} C} {W X Y Z : C}
    {f : @Quiver.Hom C cC.toQuiver W X} {g : @Quiver.Hom C cC.toQuiver X Y}
    {h : @Quiver.Hom C cC.toQuiver Y Z} :
    HEq (@CategoryStruct.comp C cC W X Z f (@CategoryStruct.comp C cC X Y Z g h))
      (@CategoryStruct.comp C cC W X Z f (@CategoryStruct.comp C cC X Y Z g h)) :=
  CategoryStruct.comp3_HEq_of_receiver_eq rfl (HEq.refl cC) (HEq.refl W) (HEq.refl X)
    (HEq.refl Y) (HEq.refl Z) (HEq.refl f) (HEq.refl g) (HEq.refl h)

/-- The threefold congruence passes separate receivers through unchanged. -/
example {C C' : Type u} {cC : CategoryStruct.{v} C} {cC' : CategoryStruct.{v} C'}
    {W X Y Z : C} {W' X' Y' Z' : C'} (hC : C = C') (hStruct : HEq cC cC')
    (hW : HEq W W') (hX : HEq X X') (hY : HEq Y Y') (hZ : HEq Z Z')
    {f : @Quiver.Hom C cC.toQuiver W X} {g : @Quiver.Hom C cC.toQuiver X Y}
    {h : @Quiver.Hom C cC.toQuiver Y Z}
    {f' : @Quiver.Hom C' cC'.toQuiver W' X'} {g' : @Quiver.Hom C' cC'.toQuiver X' Y'}
    {h' : @Quiver.Hom C' cC'.toQuiver Y' Z'}
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') :
    HEq (@CategoryStruct.comp C cC W X Z f (@CategoryStruct.comp C cC X Y Z g h))
      (@CategoryStruct.comp C' cC' W' X' Z' f' (@CategoryStruct.comp C' cC' X' Y' Z' g' h')) :=
  CategoryStruct.comp3_HEq_of_receiver_eq hC hStruct hW hX hY hZ hf hg hh

/-- On a category, the twofold congruence covers the ordinary `≫` composite. -/
example {C : Type u} [Category.{v} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    HEq (f ≫ g) (f ≫ g) :=
  CategoryStruct.comp_HEq_of_receiver_eq rfl (HEq.refl _) (HEq.refl X) (HEq.refl Y)
    (HEq.refl Z) (HEq.refl f) (HEq.refl g)

/-- On a category, the threefold congruence covers the right-associated `≫` composite. -/
example {C : Type u} [Category.{v} C] {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    HEq (f ≫ g ≫ h) (f ≫ g ≫ h) :=
  CategoryStruct.comp3_HEq_of_receiver_eq rfl (HEq.refl _) (HEq.refl W) (HEq.refl X)
    (HEq.refl Y) (HEq.refl Z) (HEq.refl f) (HEq.refl g) (HEq.refl h)

end MathlibExtTest.CategoryTheory.CategoryStruct.OrdinaryReceiverCongrClient
