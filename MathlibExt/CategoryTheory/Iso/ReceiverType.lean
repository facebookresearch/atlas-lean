/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import Mathlib.CategoryTheory.Iso

/-! Equality of complete Iso types at equal category receivers. -/

@[expose] public section

namespace CategoryTheory

universe v u

/-- Equality of the carrier, category and both endpoints identifies the full Iso types. -/
theorem isoType_eq_of_receiver_eq
    {C C' : Type u} {cC : Category.{v} C} {cC' : Category.{v} C'}
    {X Y : C} {X' Y' : C'} (hCarrier : C = C') (hCategory : HEq cC cC')
    (hX : HEq X X') (hY : HEq Y Y') : @Iso C cC X Y = @Iso C' cC' X' Y' := by
  cases hCarrier
  cases hCategory
  cases hX
  cases hY
  rfl

end CategoryTheory
