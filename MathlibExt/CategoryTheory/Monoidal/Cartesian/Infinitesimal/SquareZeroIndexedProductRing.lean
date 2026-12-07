/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroProductNaturality
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Square-zero disks of indexed products of rings

When a family of ring homomorphisms exhibits the carrier of a ring object as an indexed
product, the chosen disk of the product is the indexed product of the chosen factor disks.
The comparison is determined by the actual ring projections. For commutative ring objects
the comparison takes disk multiplication to componentwise multiplication.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped AddMonObj RingObj CommRingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe v u w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
variable {I : Type w} {P : C} {R : I → C}

local notation "HasDisk[" R "]" => HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)
local notation "D[" R "]" => firstOrderInfinitesimals R

section Ring

variable [∀ i, RingObj (R i)] [∀ i, HasDisk[R i]]
variable (p : ∀ i, P ⟶ R i) (h : IsLimit (Fan.mk P p))
variable [HasProduct (fun i ↦ D[R i])]

local notation "L" => ∏ᶜ fun i ↦ D[R i]

/-- The map to the product carrier obtained from a family of factor disk coordinates. -/
def indexedDiskCoordinate : L ⟶ P :=
  Fan.IsLimit.lift h (fun i ↦ Pi.π (fun i ↦ D[R i]) i ≫ ι (R i))

/-- The carrier map reads the given disk coordinate through each ring projection. -/
@[reassoc (attr := simp)]
theorem indexedDiskCoordinate_proj (i : I) :
    indexedDiskCoordinate p h ≫ p i = Pi.π (fun i ↦ D[R i]) i ≫ ι (R i) :=
  Fan.IsLimit.fac h _ i

variable [RingObj P] [∀ i, IsRingHom (p i)]

/-- The carrier map assembled from factor disk coordinates is square-zero. -/
theorem indexedDiskCoordinate_sq : indexedDiskCoordinate p h * indexedDiskCoordinate p h =
    (0 : L ⟶ P) := by
  apply Fan.IsLimit.hom_ext h
  intro i
  change (_ * _) ≫ p i = 0 ≫ p i
  rw [MonObj.mul_comp, indexedDiskCoordinate_proj, AddMonObj.zero_comp, comp_ι_mul_comp_ι]

variable [HasDisk[P]]

/-- The disk of a supplied indexed ring product is the native product of the factor disks.
The index type may be empty. -/
def indexedProductDiskIso : D[P] ≅ L where
  hom := Pi.lift (fun i ↦ map (p i))
  inv := lift (indexedDiskCoordinate p h) (indexedDiskCoordinate_sq p h)
  hom_inv_id := by
    apply firstOrderInfinitesimals.hom_ext
    apply Fan.IsLimit.hom_ext h
    intro i
    change ((_ ≫ _) ≫ ι P) ≫ p i = (𝟙 _ ≫ ι P) ≫ p i
    simp only [Category.assoc, lift_ι_assoc, indexedDiskCoordinate_proj, Pi.lift_comp_π_assoc,
      map_ι, Category.id_comp]
  inv_hom_id := by
    apply Pi.hom_ext
    intro i
    apply firstOrderInfinitesimals.hom_ext
    simp only [Category.assoc, Pi.lift_comp_π_assoc, map_ι, lift_ι_assoc,
      indexedDiskCoordinate_proj, Category.id_comp]

/-- The forward comparison projects by the actual induced disk map of the ring projection. -/
@[reassoc (attr := simp)]
theorem indexedProductDiskIso_hom_π (i : I) :
    (indexedProductDiskIso p h).hom ≫ Pi.π (fun i ↦ D[R i]) i = map (p i) :=
  Pi.lift_comp_π _ i

/-- The inverse comparison recovers the literal factor coordinate on each ring projection. -/
@[reassoc (attr := simp)]
theorem indexedProductDiskIso_inv_ι_proj (i : I) :
    (indexedProductDiskIso p h).inv ≫ ι P ≫ p i = Pi.π (fun i ↦ D[R i]) i ≫ ι (R i) :=
  (lift_ι_assoc _ (indexedDiskCoordinate_sq p h) (p i)).trans
    (indexedDiskCoordinate_proj p h i)

end Ring

section CommRing

variable [CommRingObj P] [∀ i, CommRingObj (R i)] [HasDisk[P]] [∀ i, HasDisk[R i]]
variable (p : ∀ i, P ⟶ R i) [∀ i, IsRingHom (p i)] (h : IsLimit (Fan.mk P p))
variable [HasProduct (fun i ↦ D[R i])]

/-- The native multiplication of the product ring disk is componentwise in the comparison. -/
@[reassoc]
theorem multiply_indexedProductDiskIso_hom :
    multiply P ≫ (indexedProductDiskIso p h).hom =
      ((indexedProductDiskIso p h).hom ⊗ₘ (indexedProductDiskIso p h).hom) ≫
        Pi.lift (fun i ↦ (Pi.π (fun i ↦ D[R i]) i ⊗ₘ Pi.π (fun i ↦ D[R i]) i) ≫
          multiply (R i)) := by
  apply Pi.hom_ext
  intro i
  simpa only [Category.assoc, indexedProductDiskIso_hom_π, Pi.lift_comp_π,
    tensorHom_comp_tensorHom_assoc] using multiply_map (p i)

end CommRing

end CategoryTheory.firstOrderInfinitesimals
