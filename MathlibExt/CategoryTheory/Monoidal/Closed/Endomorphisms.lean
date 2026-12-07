/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Internal endomorphism monoids

In a monoidal category, a single closed object `X` has an internal endomorphism
monoid `[X, X]`, with unit `MonoidalClosed.id X` and multiplication
`MonoidalClosed.comp X X X`. The first factor is applied first. No other
object needs to be closed.
-/

@[expose] public section

namespace CategoryTheory.MonoidalClosed

open Category MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For a closed object `X`, the monoid object `[X, X]` with unit
`MonoidalClosed.id X` and multiplication `MonoidalClosed.comp X X X`. -/
@[simps X, implicit_reducible]
def endMon (X : C) [Closed X] : Mon C where
  X := (ihom X).obj X
  mon :=
    { one := id X
      mul := comp X X X
      one_mul := by
        rw [← cancel_epi (λ_ _).inv, Iso.inv_hom_id]
        exact id_comp X X
      mul_one := by
        rw [← cancel_epi (ρ_ _).inv, Iso.inv_hom_id]
        exact comp_id X X
      mul_assoc := by
        rw [← cancel_epi (α_ _ _ _).inv, Iso.inv_hom_id_assoc]
        exact assoc X X X X }

/-- The unit of `endMon X` is the internal identity `MonoidalClosed.id X`. -/
@[simp]
theorem endMon_one (X : C) [Closed X] : MonObj.one (X := (endMon X).X) = id X := rfl

/-- The multiplication of `endMon X` is internal composition, first factor first. -/
@[simp]
theorem endMon_mul (X : C) [Closed X] : MonObj.mul (X := (endMon X).X) = comp X X X := rfl

end CategoryTheory.MonoidalClosed
