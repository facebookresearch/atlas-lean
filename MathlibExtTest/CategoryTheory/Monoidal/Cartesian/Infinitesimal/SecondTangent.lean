/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SecondTangent
public import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
Consumer tests for the canonical flip and the two distinct projections of the second tangent.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed PointedTangent

attribute [local instance] BraidedCategory.ofCartesianMonoidalCategory

universe v u

namespace SecondTangentTest

section General

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {D M N : C} [Closed D] (zero : 𝟙_ C ⟶ D)

example (f : M ⟶ N) :
    (ihom D).map ((ihom D).map f) ≫ (ihomInterchange D D).hom.app N =
      (ihomInterchange D D).hom.app M ≫ (ihom D).map ((ihom D).map f) :=
  (ihomInterchange D D).hom.naturality f

example : (ihomInterchange D D).hom.app M ≫ (ihomInterchange D D).hom.app M = 𝟙 _ := flip_sq M

example :
    (ihomInterchange D D).hom.app M ≫ (outerProjection zero).app M = (innerProjection zero).app M :=
  flip_outerProjection zero M

example :
    (ihomInterchange D D).hom.app M ≫ (innerProjection zero).app M = (outerProjection zero).app M :=
  flip_innerProjection zero M

end General

/-- This family distinguishes the two Boolean parameters. -/
private def paths : (PUnit : Type) ⟶ (ihom (Bool : Type)).obj ((ihom (Bool : Type)).obj ℕ) :=
  ↾fun _ ↦ ↾fun outer ↦ ↾fun inner ↦ (if outer then 10 else 0) + (if inner then 1 else 0)

example : uncurry (uncurry (paths ≫ (ihomInterchange (Bool : Type) Bool).hom.app ℕ))
    (true, (false, PUnit.unit)) = 10 := by
  rw [ihomInterchange_hom_uncurry]
  rfl

example : uncurry (uncurry (paths ≫ (ihomInterchange (Bool : Type) Bool).inv.app ℕ))
    (false, (true, PUnit.unit)) = 1 := by
  rw [ihomInterchange_inv_uncurry]
  rfl

end SecondTangentTest
