/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroProduct

/-!
# Scalar action and the square-zero product

For a commutative ring object `R`, the canonical product on the square-zero equalizer `D`
commutes with the multiplicative scalar action on either input. Each identity is an equality
of morphisms with the indicated associator and, for the second input, interchange of the
scalar and the first disk. At an arbitrary parameter the identities read
`(r • x) y = r • (xy) = x (r • y)` for the actual disk product.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (lift lift_fst_assoc lift_snd_assoc)
open scoped CommRingObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]

local notation "D" => firstOrderInfinitesimals R
local notation "σ" => ModObj.smul (M := R) (X := D)
local notation "pairLift" => CartesianMonoidalCategory.lift

/-- From `(R ⊗ D) ⊗ D`, scaling the first disk and multiplying equals multiplying the
two disk inputs after reassociation and scaling the product. -/
@[reassoc]
theorem multiply_after_smul_first :
    σ ▷ D ≫ multiply R = (α_ R D D).hom ≫ (R ◁ multiply R) ≫ σ := by
  apply firstOrderInfinitesimals.hom_ext
  simp [Category.assoc, MonObj.comp_mul, mul_assoc]

/-- From `D ⊗ (R ⊗ D)`, scaling the second disk and multiplying equals moving the scalar
past the first disk, multiplying the disk inputs, and scaling the product. -/
@[reassoc]
theorem multiply_after_smul_second :
    D ◁ σ ≫ multiply R =
      (α_ D R D).inv ≫ (β_ D R).hom ▷ D ≫ (α_ R D D).hom ≫ (R ◁ multiply R) ≫ σ := by
  apply firstOrderInfinitesimals.hom_ext
  simp [Category.assoc, MonObj.comp_mul, mul_left_comm]

/-- At any parameter `T`, the coordinate of the scaled product of `x` and `y` is the scalar
`r` times the product of their coordinates in `R`. -/
theorem smul_multiply_points_ι {T : C} (r : T ⟶ R) (x y : T ⟶ D) :
    (r • (pairLift x y ≫ multiply R)) ≫ ι R = r * ((x ≫ ι R) * (y ≫ ι R)) := by
  rw [smul_comp_ι, Category.assoc, multiply_ι, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc]

/-- At any parameter `T`, multiplying after scaling the first generalized disk point equals
scaling the product of the original points. -/
theorem multiply_smul_first_points {T : C} (r : T ⟶ R) (x y : T ⟶ D) :
    pairLift (r • x) y ≫ multiply R = r • (pairLift x y ≫ multiply R) := by
  apply firstOrderInfinitesimals.hom_ext
  rw [smul_multiply_points_ι]
  simp [Category.assoc, MonObj.comp_mul, smul_comp_ι, mul_assoc]

/-- At any parameter `T`, multiplying after scaling the second generalized disk point equals
scaling the product of the original points. -/
theorem multiply_smul_second_points {T : C} (r : T ⟶ R) (x y : T ⟶ D) :
    pairLift x (r • y) ≫ multiply R = r • (pairLift x y ≫ multiply R) := by
  apply firstOrderInfinitesimals.hom_ext
  rw [smul_multiply_points_ι]
  simp [Category.assoc, MonObj.comp_mul, smul_comp_ι, mul_left_comm]

end CategoryTheory.firstOrderInfinitesimals
