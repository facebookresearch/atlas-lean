/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.Tangent
public import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
Consumer tests for the pointed tangent projection, zero section, and change of exponent.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed PointedTangent

universe v u

namespace PointedTangentTest

section General

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {D M N : C} [Closed D] (zero : 𝟙_ C ⟶ D)

example (f : M ⟶ N) :
    (bundleMap zero f).left ≫ (bundle zero N).hom = (bundle zero M).hom ≫ f :=
  (projection zero).naturality f

example (f : M ⟶ N) :
    (zeroSection (D := D)).app M ≫ (ihom D).map f ≫ (projection zero).app N = f := by
  rw [← (zeroSection (D := D)).naturality_assoc, zeroSection_projection, Functor.id_map]
  exact Category.comp_id f

end General

private def atFalse : 𝟙_ (Type) ⟶ Bool := ↾fun _ ↦ false
private def atTrue : 𝟙_ (Type) ⟶ Bool := ↾fun _ ↦ true
private def neg : (Bool : Type) ⟶ Bool := ↾Bool.not

/-- Negating the exponent interchanges the two distinct base evaluations. -/
example : (pre neg).app ℕ ≫ (projection atFalse).app ℕ = (projection atTrue).app ℕ :=
  pre_projection atFalse neg atTrue rfl ℕ

example : uncurry ((zeroSection (D := Bool)).app ℕ) (true, (7 : ℕ)) = (7 : ℕ) := by
  change uncurry (curry (snd (Bool : Type) (ℕ : Type))) (true, 7) = 7
  rw [uncurry_curry]
  rfl

end PointedTangentTest
