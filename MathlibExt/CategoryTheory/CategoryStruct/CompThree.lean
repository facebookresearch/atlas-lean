/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.CategoryStruct.ReceiverCongr

/-! Whole threefold composition preserving separate raw category-structure receivers. -/

@[expose] public section

namespace CategoryTheory.CategoryStruct

universe v u

/-- Threefold raw composition retains all four endpoints and both full structure receivers. -/
theorem comp3_HEq_of_receiver_eq
    {C C' : Type u} {cC : CategoryStruct.{v} C} {cC' : CategoryStruct.{v} C'}
    {W X Y Z : C} {W' X' Y' Z' : C'} (hC : C = C') (hStruct : HEq cC cC')
    (hW : HEq W W') (hX : HEq X X') (hY : HEq Y Y') (hZ : HEq Z Z')
    {f : @Quiver.Hom C cC.toQuiver W X}
    {g : @Quiver.Hom C cC.toQuiver X Y}
    {h : @Quiver.Hom C cC.toQuiver Y Z}
    {f' : @Quiver.Hom C' cC'.toQuiver W' X'}
    {g' : @Quiver.Hom C' cC'.toQuiver X' Y'}
    {h' : @Quiver.Hom C' cC'.toQuiver Y' Z'}
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') :
    HEq (@CategoryStruct.comp C cC W X Z f (@CategoryStruct.comp C cC X Y Z g h))
      (@CategoryStruct.comp C' cC' W' X' Z' f' (@CategoryStruct.comp C' cC' X' Y' Z' g' h')) := by
  cases hC
  cases hStruct
  cases hW
  cases hX
  cases hY
  cases hZ
  cases hf
  cases hg
  cases hh
  rfl

end CategoryTheory.CategoryStruct

#print axioms CategoryTheory.CategoryStruct.comp3_HEq_of_receiver_eq
