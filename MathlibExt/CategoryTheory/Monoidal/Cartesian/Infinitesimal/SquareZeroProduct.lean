/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZero

/-!
# The product of two square-zero infinitesimals

For the square-zero equalizer `D` of a commutative ring object `R`, multiplication in `R`
restricts to a morphism `D ⊗ D ⟶ D`. Its coordinate is the product of the two coordinates.
The product axes are `d ↦ (d, 0)` and `d ↦ (0, d)`. Both send zero to `(0, 0)`, and
multiplication is zero on each axis.

## References

* A. Kock, *Synthetic Differential Geometry*, 2nd ed., Cambridge University Press, 2006,
  §I.4, Exercise 4.2, for the multiplication of first-order infinitesimals and the two axes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit fst snd)
open scoped AddMonObj CommRingObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

section Axes

variable (R : C) [RingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]

local notation "D" => firstOrderInfinitesimals R

/-- The two axes `D ⟶ D ⊗ D`: `false` gives `(d, 0)` and `true` gives `(0, d)`. -/
def productAxis (b : Bool) : D ⟶ D ⊗ D :=
  match b with
  | false => CartesianMonoidalCategory.lift (𝟙 D) (toUnit D ≫ zero R)
  | true => CartesianMonoidalCategory.lift (toUnit D ≫ zero R) (𝟙 D)

/-- The origin of `D ⊗ D` is the pair of zero points. -/
def productOrigin : 𝟙_ C ⟶ D ⊗ D := CartesianMonoidalCategory.lift (zero R) (zero R)

/-- Either product axis sends the zero point of `D` to the origin of `D ⊗ D`. -/
@[reassoc (attr := simp)]
theorem zero_productAxis (b : Bool) : zero R ≫ productAxis R b = productOrigin R := by
  have h : zero R ≫ toUnit D = 𝟙 (𝟙_ C) := CartesianMonoidalCategory.toUnit_unique _ _
  cases b <;> simp [productAxis, productOrigin, h, ← Category.assoc]

end Axes

section Product

variable (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]

local notation "D" => firstOrderInfinitesimals R

/-- The morphism `D ⊗ D ⟶ D` given by the square-zero lift of the product of the
first and second coordinates in `R`. -/
def multiply : D ⊗ D ⟶ D :=
  firstOrderInfinitesimals.lift ((fst D D ≫ ι R) * (snd D D ≫ ι R)) (by
    rw [mul_mul_mul_comm, comp_ι_mul_comp_ι, zero_mul])

/-- The coordinate of the infinitesimal product is the product of the two coordinates. -/
@[reassoc (attr := simp)]
theorem multiply_ι : multiply R ≫ ι R = (fst D D ≫ ι R) * (snd D D ≫ ι R) :=
  lift_ι _ _

/-- Multiplication takes either product axis to the constant zero of `D`. -/
@[reassoc (attr := simp)]
theorem productAxis_multiply (b : Bool) : productAxis R b ≫ multiply R = toUnit D ≫ zero R := by
  apply firstOrderInfinitesimals.hom_ext
  cases b <;> simp [productAxis, Category.assoc, MonObj.comp_mul, AddMonObj.comp_zero]

end Product

end CategoryTheory.firstOrderInfinitesimals
