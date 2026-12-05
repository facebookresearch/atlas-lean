/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Zero objects in a module category

For a monoid object `A` in a closed monoidal category, a zero object `Z` has a
unique `A`-action because `Z` is terminal. Tensoring by `A` is a left adjoint,
so it preserves `Z` as an initial object. This makes the unique carrier maps
out of `Z` module-linear, while terminality makes maps into `Z` module-linear.
These maps exhibit the resulting module as a zero object.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
universe u v

open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.MonObj

namespace CategoryTheory.Mod.ZeroObjects

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]
  (A : C) [MonObj A] (Z : C) (hZ : IsZero Z)

/-- Equip a zero object with its unique module action. -/
def object : Mod C A where
  X := Z
  mod :=
    { smul := hZ.isTerminal.from (A ⊗ Z)
      one_smul := hZ.isTerminal.hom_ext _ _
      mul_smul := hZ.isTerminal.hom_ext _ _ }

omit [MonoidalClosed C] in
/-- The module constructor retains the given carrier. -/
theorem object_X : (object A Z hZ).X = Z := rfl

/-- The unique map from the zero carrier is module-linear. -/
def fromZero (M : Mod C A) : object A Z hZ ⟶ M := by
  letI : PreservesColimitsOfSize.{0, 0} (tensorLeft A) :=
    (ihom.adjunction A).leftAdjoint_preservesColimits
  refine Mod.Hom.mk' (hZ.isInitial.to M.X) ?_
  exact (IsInitial.isInitialObj (tensorLeft A) Z hZ.isInitial).hom_ext _ _

/-- The unique map to the zero carrier is module-linear. -/
def toZero (M : Mod C A) : M ⟶ object A Z hZ :=
  Mod.Hom.mk' (hZ.isTerminal.from M.X) (hZ.isTerminal.hom_ext _ _)

/-- The module over a zero carrier is a zero object in the module category. -/
theorem object_isZero : IsZero (object A Z hZ) where
  unique_to M :=
    ⟨{ default := fromZero A Z hZ M
       uniq := fun f => by
         apply Mod.hom_ext
         exact hZ.isInitial.hom_ext _ _ }⟩
  unique_from M :=
    ⟨{ default := toZero A Z hZ M
       uniq := fun f => by
         apply Mod.hom_ext
         exact hZ.isTerminal.hom_ext _ _ }⟩

include Z hZ in
/-- A zero carrier gives a zero object in the module category. -/
theorem hasZeroObject : HasZeroObject (Mod C A) := (object_isZero A Z hZ).hasZeroObject

end CategoryTheory.Mod.ZeroObjects
