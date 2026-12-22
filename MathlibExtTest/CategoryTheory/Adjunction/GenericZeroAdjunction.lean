/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.CategoryTheory.Adjunction.Basic

/-! The constant functor at an object with unique incoming and outgoing maps is self-adjoint. -/
set_option autoImplicit false
noncomputable section

open CategoryTheory

namespace GenericZeroAdjunction

universe u v

variable {C : Type u} [Category.{v} C] (z : C)

private abbrev Z : C ⥤ C := (Functor.const C).obj z

variable (outgoing : ∀ Y : C, Unique (z ⟶ Y))
  (incoming : ∀ X : C, Unique (X ⟶ z))

private def zeroCore : Adjunction.CoreHomEquiv (Z z) (Z z) where
  homEquiv X Y := @Equiv.ofUnique (z ⟶ Y) (X ⟶ z) (outgoing Y) (incoming X)
  homEquiv_naturality_left_symm := by
    intro X' X Y f g
    let witness : Unique ((Z z).obj X' ⟶ Y) := outgoing Y
    exact (witness.uniq _).trans (witness.uniq _).symm
  homEquiv_naturality_right := by
    intro X Y Y' f g
    let witness : Unique (X ⟶ (Z z).obj Y') := incoming X
    exact (witness.uniq _).trans (witness.uniq _).symm

/-- The two adjoints are the same constant endofunctor. -/
def zeroAdjunction : (Functor.const C).obj z ⊣ (Functor.const C).obj z :=
  Adjunction.mkOfHomEquiv (zeroCore z outgoing incoming)

/-- The unit is the specified unique map into `z`. -/
theorem unit_app (X : C) :
    (zeroAdjunction z outgoing incoming).unit.app X = (incoming X).default := rfl

/-- The counit is the specified unique map out of `z`. -/
theorem counit_app (Y : C) :
    (zeroAdjunction z outgoing incoming).counit.app Y = (outgoing Y).default := rfl

end GenericZeroAdjunction
