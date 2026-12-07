/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIndexedProductRing

/-!
# Selecting factors of indexed square-zero disks

Given two supplied carrier products, selecting the factors along `u : J → I`
induces a native map of disks. Under the indexed disk comparisons this is the
ordinary indexed-product map selecting those factors. The comparison commutes
with native disk multiplication; `u` need not be injective or surjective.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe v c i j

variable {C : Type c} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type i} {J : Type j} {P Q : C} {R : I → C}
  (u : J → I) (p : ∀ i, P ⟶ R i) (q : ∀ j, Q ⟶ R (u j))
  (hq : IsLimit (Fan.mk Q q))

local notation "HasDisk[" R "]" => HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)
local notation "D[" R "]" => firstOrderInfinitesimals R
/-- The carrier map is the native fan lift for the selected projections. -/
abbrev selectedFanLift : P ⟶ Q := Fan.IsLimit.lift hq (fun j ↦ p (u j))

local notation "r" => selectedFanLift u p q hq

section Ring

variable [RingObj P] [RingObj Q] [∀ i, RingObj (R i)]
  [∀ i, IsRingHom (p i)] [∀ j, IsRingHom (q j)]

/-- The native fan lift of the selected ring projections preserves the given ring structures. -/
theorem isRingHom_selectedFanLift : IsRingHom r := by
  have leg (j : J) : r ≫ q j = p (u j) := Fan.IsLimit.fac hq _ j
  have tensorLeg (j : J) : (r ⊗ₘ r) ≫ (q j ⊗ₘ q j) = p (u j) ⊗ₘ p (u j) := by
    rw [tensorHom_comp_tensorHom, leg]
  refine { zero_hom := ?_, add_hom := ?_, one_hom := ?_, mul_hom := ?_ }
  · apply Fan.IsLimit.hom_ext hq
    intro j
    change (ζ ≫ r) ≫ q j = ζ ≫ q j
    simp only [Category.assoc, leg, IsAddMonHom.zero_hom]
  · apply Fan.IsLimit.hom_ext hq
    intro j
    change (σ ≫ r) ≫ q j = ((r ⊗ₘ r) ≫ σ) ≫ q j
    simp only [Category.assoc, leg, IsAddMonHom.add_hom]
    rw [← Category.assoc, tensorLeg]
  · apply Fan.IsLimit.hom_ext hq
    intro j
    change (η ≫ r) ≫ q j = η ≫ q j
    simp only [Category.assoc, leg, IsMonHom.one_hom]
  · apply Fan.IsLimit.hom_ext hq
    intro j
    change (μ ≫ r) ≫ q j = ((r ⊗ₘ r) ≫ μ) ≫ q j
    simp only [Category.assoc, leg, IsMonHom.mul_hom]
    rw [← Category.assoc, tensorLeg]

variable [HasDisk[P]] [HasDisk[Q]]

/-- Apply the native equalizer map to the carrier fan lift, using its ring-homomorphism proof. -/
def indexedDiskReindex : D[P] ⟶ D[Q] :=
  letI := isRingHom_selectedFanLift u p q hq
  map r

/-- The selected coordinate of the disk reindexing is the original coordinate followed by
its selected ring projection. -/
@[reassoc]
theorem indexedDiskReindex_ι_proj (j : J) :
    indexedDiskReindex u p q hq ≫ firstOrderInfinitesimals.ι Q ≫ q j =
      firstOrderInfinitesimals.ι P ≫ p (u j) := by
  let := isRingHom_selectedFanLift u p q hq
  change map r ≫ firstOrderInfinitesimals.ι Q ≫ q j = _
  have h : r ≫ q j = p (u j) := Fan.IsLimit.fac hq _ j
  rw [map_ι_assoc, h]

variable [∀ i, HasDisk[R i]] (hp : IsLimit (Fan.mk P p))
  [HasProduct (fun i ↦ D[R i])] [HasProduct (fun j ↦ D[R (u j)])]

/-- Under the two native indexed disk comparisons, the disk map of the selected carrier
lift is the native `Pi.map'` of the chosen factors. -/
@[reassoc]
theorem indexedProductDiskIso_reindex :
    indexedDiskReindex u p q hq ≫ (indexedProductDiskIso q hq).hom =
      (indexedProductDiskIso p hp).hom ≫ Pi.map' u (fun _ ↦ 𝟙 _) := by
  apply Pi.hom_ext
  intro j
  apply firstOrderInfinitesimals.hom_ext
  simp only [Category.assoc, indexedProductDiskIso_hom_π_assoc, Pi.map'_comp_π_assoc,
    Category.id_comp, map_ι, indexedDiskReindex_ι_proj]

end Ring

section CommRing

variable [CommRingObj P] [CommRingObj Q] [∀ i, CommRingObj (R i)]
  [∀ i, IsRingHom (p i)] [∀ j, IsRingHom (q j)]
  [HasDisk[P]] [HasDisk[Q]] [∀ i, HasDisk[R i]]
  (hp : IsLimit (Fan.mk P p))
  [HasProduct (fun i ↦ D[R i])] [HasProduct (fun j ↦ D[R (u j)])]

/-- Multiply in the source disk and select factors, or reindex both disk inputs and
multiply in the target disk. The resulting maps into the native target product agree. -/
@[reassoc]
theorem multiply_indexedProductDiskIso_reindex :
    multiply P ≫ (indexedProductDiskIso p hp).hom ≫ Pi.map' u (fun _ ↦ 𝟙 _) =
      (indexedDiskReindex u p q hq ⊗ₘ indexedDiskReindex u p q hq) ≫
        multiply Q ≫ (indexedProductDiskIso q hq).hom := by
  rw [← indexedProductDiskIso_reindex u p q hq hp]
  let := isRingHom_selectedFanLift u p q hq
  exact multiply_map_assoc r _

end CommRing

end CategoryTheory.firstOrderInfinitesimals
