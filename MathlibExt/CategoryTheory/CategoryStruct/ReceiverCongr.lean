/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import Mathlib.CategoryTheory.Category.Basic

/-! Composition congruence retaining separate raw category-structure receivers. -/

@[expose] public section

namespace CategoryTheory.CategoryStruct

universe v u

/-- Equal raw receivers and endpoints preserve composition without category laws. -/
theorem comp_HEq_of_receiver_eq
    {C C' : Type u} {cC : CategoryStruct.{v} C} {cC' : CategoryStruct.{v} C'}
    {X Y Z : C} {X' Y' Z' : C'} (hC : C = C') (hStruct : HEq cC cC')
    (hX : HEq X X') (hY : HEq Y Y') (hZ : HEq Z Z')
    {f : @Quiver.Hom C cC.toQuiver X Y} {g : @Quiver.Hom C cC.toQuiver Y Z}
    {f' : @Quiver.Hom C' cC'.toQuiver X' Y'}
    {g' : @Quiver.Hom C' cC'.toQuiver Y' Z'} (hf : HEq f f') (hg : HEq g g') :
    HEq (@CategoryStruct.comp C cC X Y Z f g)
      (@CategoryStruct.comp C' cC' X' Y' Z' f' g') := by
  cases hC
  cases hStruct
  cases hX
  cases hY
  cases hZ
  cases hf
  cases hg
  rfl

end CategoryTheory.CategoryStruct

#print axioms CategoryTheory.CategoryStruct.comp_HEq_of_receiver_eq
