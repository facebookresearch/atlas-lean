/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroProduct

/-!
# The additive group of the square-zero disk in characteristic two

When the global element `2` of a commutative ring object vanishes, so does its restriction to
any stage. Thus the sum of two square-zero coordinates is square-zero, even when their product
is nonzero. The disk inherits addition and zero, and every element is its own additive inverse.
The disk multiplication distributes over this addition.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst snd toUnit toUnit_unique)
open scoped AddMonObj RingObj CommRingObj

namespace CategoryTheory.firstOrderInfinitesimals

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R]

private theorem two_zero_at (h₂ : (2 : 𝟙_ C ⟶ R) = 0) (T : C) : (2 : T ⟶ R) = 0 := by
  have hone : toUnit T ≫ (1 : 𝟙_ C ⟶ R) = (1 : T ⟶ R) := by
    simp only [Hom.one_def]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (fun f ↦ f ≫ MonObj.one) (toUnit_unique (toUnit T ≫ toUnit (𝟙_ C)) (toUnit T)))
  have h := congrArg (fun x : 𝟙_ C ⟶ R ↦ toUnit T ≫ x) h₂
  simpa only [one_add_one_eq_two, AddMonObj.comp_zero] using
    (show (1 : T ⟶ R) + 1 = toUnit T ≫ (0 : 𝟙_ C ⟶ R) from by
      rw [← hone, ← AddMonObj.comp_add, one_add_one_eq_two, h])

private theorem self_add_zero (h₂ : (2 : 𝟙_ C ⟶ R) = 0) {T : C} (x : T ⟶ R) : x + x = 0 := by
  rw [← two_mul, two_zero_at R h₂ T, zero_mul]

variable [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]

local notation "D" => firstOrderInfinitesimals R

/-- The ambient addition factors through the disk when the global element `2` is zero. -/
def add (h₂ : (2 : 𝟙_ C ⟶ R) = 0) : D ⊗ D ⟶ D :=
  let x := fst D D ≫ ι R
  let y := snd D D ≫ ι R
  firstOrderInfinitesimals.lift (x + y) (by
    have hx : x * x = 0 := comp_ι_mul_comp_ι R (fst D D)
    have hy : y * y = 0 := comp_ι_mul_comp_ι R (snd D D)
    rw [add_mul, mul_add, mul_add, hx, hy, zero_add, add_zero, mul_comm y x]
    exact self_add_zero R h₂ (x * y))

/-- The disk addition has the sum of the two ambient coordinates as its coordinate. -/
@[reassoc (attr := simp)]
theorem add_ι (h₂ : (2 : 𝟙_ C ⟶ R) = 0) :
    add R h₂ ≫ ι R = (fst D D ≫ ι R) + (snd D D ≫ ι R) := by
  unfold add
  apply lift_ι

/-- At every stage the coordinate of the disk sum is the ambient sum. -/
@[reassoc]
theorem lift_add_ι (h₂ : (2 : 𝟙_ C ⟶ R) = 0) {T : C} (x y : T ⟶ D) :
    CartesianMonoidalCategory.lift x y ≫ add R h₂ ≫ ι R = (x ≫ ι R) + (y ≫ ι R) := by
  rw [add_ι, AddMonObj.comp_add]
  simp

/-- At every stage the coordinate of the native disk product is the ambient product. -/
@[reassoc]
theorem lift_multiply_ι {T : C} (x y : T ⟶ D) :
    CartesianMonoidalCategory.lift x y ≫ multiply R ≫ ι R = (x ≫ ι R) * (y ≫ ι R) := by
  rw [multiply_ι, MonObj.comp_mul]
  simp

/-- The disk is an additive group object with zero given by the existing zero point, addition
by the factored ambient addition, and negation by the identity. -/
@[instance_reducible]
def addGrpObj (h₂ : (2 : 𝟙_ C ⟶ R) = 0) : AddGrpObj D where
  zero := zero R
  add := add R h₂
  neg := 𝟙 D
  zero_add := by
    apply firstOrderInfinitesimals.hom_ext
    simp [Category.assoc, AddMonObj.comp_add, AddMonObj.comp_zero,
      CartesianMonoidalCategory.leftUnitor_hom]
  add_zero := by
    apply firstOrderInfinitesimals.hom_ext
    simp [Category.assoc, AddMonObj.comp_add, AddMonObj.comp_zero,
      CartesianMonoidalCategory.rightUnitor_hom]
  add_assoc := by
    apply firstOrderInfinitesimals.hom_ext
    simp [Category.assoc, AddMonObj.comp_add, _root_.add_assoc]
  left_neg := by
    apply firstOrderInfinitesimals.hom_ext
    simpa only [Category.assoc, lift_add_ι, Category.id_comp, zero_ι, AddMonObj.comp_zero] using
      self_add_zero R h₂ (ι R)
  right_neg := by
    apply firstOrderInfinitesimals.hom_ext
    simpa only [Category.assoc, lift_add_ι, Category.id_comp, zero_ι, AddMonObj.comp_zero] using
      self_add_zero R h₂ (ι R)

/-- The induced additive group object on the disk is commutative. -/
theorem isCommAddMonObj_addGrpObj (h₂ : (2 : 𝟙_ C ⟶ R) = 0) :
    letI := addGrpObj R h₂
    IsCommAddMonObj D := by
  let := addGrpObj R h₂
  constructor
  apply firstOrderInfinitesimals.hom_ext
  change ((β_ D D).hom ≫ add R h₂) ≫ ι R = add R h₂ ≫ ι R
  simp [Category.assoc, AddMonObj.comp_add, _root_.add_comm]

/-- The native disk multiplication distributes on the left over the factored addition at
any generalized-element stage. -/
theorem multiply_add (h₂ : (2 : 𝟙_ C ⟶ R) = 0) {T : C} (x y z : T ⟶ D) :
    CartesianMonoidalCategory.lift x (CartesianMonoidalCategory.lift y z ≫ add R h₂) ≫
        multiply R =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift x y ≫ multiply R)
        (CartesianMonoidalCategory.lift x z ≫ multiply R) ≫ add R h₂ := by
  apply firstOrderInfinitesimals.hom_ext
  simp only [Category.assoc, lift_multiply_ι, lift_add_ι, _root_.mul_add]

/-- The native disk multiplication distributes on the right over the factored addition at
any generalized-element stage. -/
theorem add_multiply (h₂ : (2 : 𝟙_ C ⟶ R) = 0) {T : C} (x y z : T ⟶ D) :
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift x y ≫ add R h₂) z ≫
        multiply R =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift x z ≫ multiply R)
        (CartesianMonoidalCategory.lift y z ≫ multiply R) ≫ add R h₂ := by
  apply firstOrderInfinitesimals.hom_ext
  simp only [Category.assoc, lift_multiply_ι, lift_add_ι, _root_.add_mul]

end CategoryTheory.firstOrderInfinitesimals
