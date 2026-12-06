/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroProductNaturality

/-!
# Square-zero loci of product rings

When the ring projections exhibit the carrier of a ring object as a product, the chosen
square-zero locus is the Cartesian product of the chosen loci of the factors. The forward
map uses the ring projections on disks; the inverse lifts the two square-zero coordinates
to the product ring. For commutative rings the comparison identifies the existing disk
multiplication with componentwise multiplication.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst snd)
open scoped AddMonObj RingObj CommRingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

local notation "HasDisk[" R "]" => HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)
local notation "D[" R "]" => firstOrderInfinitesimals R

section Ring

variable {P R S : C} [RingObj R] [RingObj S] [HasDisk[R]] [HasDisk[S]]
  (p : P ⟶ R) (q : P ⟶ S) (h : IsLimit (BinaryFan.mk p q))

private def pairedCoordinate : D[R] ⊗ D[S] ⟶ P :=
  BinaryFan.IsLimit.lift h (fst _ _ ≫ ι R) (snd _ _ ≫ ι S)

private theorem pairedCoordinate_fst : pairedCoordinate p q h ≫ p = fst _ _ ≫ ι R :=
  BinaryFan.IsLimit.lift_fst h _ _

private theorem pairedCoordinate_snd : pairedCoordinate p q h ≫ q = snd _ _ ≫ ι S :=
  BinaryFan.IsLimit.lift_snd h _ _

variable [RingObj P] [IsRingHom p] [IsRingHom q]

private theorem pairedCoordinate_sq : pairedCoordinate p q h * pairedCoordinate p q h = 0 := by
  apply BinaryFan.IsLimit.hom_ext h
  · change (_ * _) ≫ p = 0 ≫ p
    rw [MonObj.mul_comp, pairedCoordinate_fst, AddMonObj.zero_comp, comp_ι_mul_comp_ι]
  · change (_ * _) ≫ q = 0 ≫ q
    rw [MonObj.mul_comp, pairedCoordinate_snd, AddMonObj.zero_comp, comp_ι_mul_comp_ι]

variable [HasDisk[P]]

/-- The disk of a product ring is the Cartesian product of the factor disks. The hypothesis
on the two native ring maps specifies the product on the underlying carriers. -/
@[no_expose]
def productDiskIso : D[P] ≅ D[R] ⊗ D[S] where
  hom := CartesianMonoidalCategory.lift (map p) (map q)
  inv := lift (pairedCoordinate p q h) (pairedCoordinate_sq p q h)
  hom_inv_id := by
    apply firstOrderInfinitesimals.hom_ext
    apply BinaryFan.IsLimit.hom_ext h
    · change ((_ ≫ _) ≫ ι P) ≫ p = (𝟙 _ ≫ ι P) ≫ p
      simp only [Category.assoc, lift_ι_assoc, pairedCoordinate_fst,
        CartesianMonoidalCategory.lift_fst_assoc, map_ι, Category.id_comp]
    · change ((_ ≫ _) ≫ ι P) ≫ q = (𝟙 _ ≫ ι P) ≫ q
      simp only [Category.assoc, lift_ι_assoc, pairedCoordinate_snd,
        CartesianMonoidalCategory.lift_snd_assoc, map_ι, Category.id_comp]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · apply firstOrderInfinitesimals.hom_ext
      simp only [Category.assoc, CartesianMonoidalCategory.lift_fst_assoc, map_ι,
        lift_ι_assoc, pairedCoordinate_fst, Category.id_comp]
    · apply firstOrderInfinitesimals.hom_ext
      simp only [Category.assoc, CartesianMonoidalCategory.lift_snd_assoc, map_ι,
        lift_ι_assoc, pairedCoordinate_snd, Category.id_comp]

/-- The first projection of the comparison is the disk map of the first ring projection. -/
@[reassoc (attr := simp)]
theorem productDiskIso_hom_fst : (productDiskIso p q h).hom ≫ fst _ _ = map p :=
  CartesianMonoidalCategory.lift_fst _ _

/-- The second projection of the comparison is the disk map of the second ring projection. -/
@[reassoc (attr := simp)]
theorem productDiskIso_hom_snd : (productDiskIso p q h).hom ≫ snd _ _ = map q :=
  CartesianMonoidalCategory.lift_snd _ _

/-- Reading the inverse through the first ring projection recovers the first coordinate. -/
@[reassoc (attr := simp)]
theorem productDiskIso_inv_ι_fst : (productDiskIso p q h).inv ≫ ι P ≫ p = fst _ _ ≫ ι R :=
  (lift_ι_assoc _ (pairedCoordinate_sq p q h) p).trans
    (pairedCoordinate_fst p q h)

/-- Reading the inverse through the second ring projection recovers the second coordinate. -/
@[reassoc (attr := simp)]
theorem productDiskIso_inv_ι_snd : (productDiskIso p q h).inv ≫ ι P ≫ q = snd _ _ ≫ ι S :=
  (lift_ι_assoc _ (pairedCoordinate_sq p q h) q).trans
    (pairedCoordinate_snd p q h)

end Ring

section CommRing

variable {P R S : C} [CommRingObj P] [CommRingObj R] [CommRingObj S]
  [HasDisk[P]] [HasDisk[R]] [HasDisk[S]]
  (p : P ⟶ R) (q : P ⟶ S) [IsRingHom p] [IsRingHom q]
  (h : IsLimit (BinaryFan.mk p q))

/-- The comparison takes native disk multiplication to the pair of factor multiplications. -/
@[reassoc]
theorem multiply_productDiskIso_hom :
    multiply P ≫ (productDiskIso p q h).hom =
      ((productDiskIso p q h).hom ⊗ₘ (productDiskIso p q h).hom) ≫
        CartesianMonoidalCategory.lift
          ((fst D[R] D[S] ⊗ₘ fst D[R] D[S]) ≫ multiply R)
          ((snd D[R] D[S] ⊗ₘ snd D[R] D[S]) ≫ multiply S) := by
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [Category.assoc, productDiskIso_hom_fst, CartesianMonoidalCategory.lift_fst,
      tensorHom_comp_tensorHom_assoc] using multiply_map p
  · simpa only [Category.assoc, productDiskIso_hom_snd, CartesianMonoidalCategory.lift_snd,
      tensorHom_comp_tensorHom_assoc] using multiply_map q

end CommRing

end CategoryTheory.firstOrderInfinitesimals
