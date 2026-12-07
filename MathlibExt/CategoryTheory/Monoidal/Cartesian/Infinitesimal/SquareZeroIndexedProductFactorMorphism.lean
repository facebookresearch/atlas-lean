/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIndexedProductReindex

/-!
# Selecting and mapping factors of indexed square-zero disks

A family of ring maps out of selected factors induces a map between two supplied
carrier products. The native disk comparisons identify the disk map of this carrier
lift with the indexed product map of the selected factor disk morphisms.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped AddMonObj RingObj CommRingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe v c i j

variable {C : Type c} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type i} {J : Type j} {P Q : C} {R : I → C} {S : J → C}
  (u : J → I) (p : ∀ i, P ⟶ R i) (q : ∀ j, Q ⟶ S j) (f : ∀ j, R (u j) ⟶ S j)
  (hq : IsLimit (Fan.mk Q q))

local notation "HasDisk[" R "]" => HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)
local notation "D[" R "]" => firstOrderInfinitesimals R
local notation "legs" => (fun j ↦ p (u j) ≫ f j)
local notation "r" => selectedFanLift (id : J → J) legs q hq

/-- The native carrier fan lift has the composites of the selected projections and the
factor maps as its legs. -/
abbrev factorMorphismCarrierLift : P ⟶ Q := r

section Ring

variable [RingObj P] [RingObj Q] [∀ i, RingObj (R i)] [∀ j, RingObj (S j)]
  [∀ i, IsRingHom (p i)] [∀ j, IsRingHom (q j)] [∀ j, IsRingHom (f j)]

/-- The native carrier lift preserves the supplied ring structures. -/
theorem isRingHom_factorMorphismCarrierLift : IsRingHom (factorMorphismCarrierLift u p q f hq) :=
  isRingHom_selectedFanLift (id : J → J) legs q hq

variable [HasDisk[P]] [HasDisk[Q]]

/-- The native disk morphism of the carrier lift for a family of selected factor maps. -/
def indexedDiskFactorMorphism : D[P] ⟶ D[Q] :=
  indexedDiskReindex (id : J → J) legs q hq

variable [∀ i, HasDisk[R i]] [∀ j, HasDisk[S j]] [HasProduct (fun j ↦ D[S j])]

/-- Each actual target disk projection is the selected source disk projection followed by
its factor disk morphism. -/
@[reassoc]
theorem indexedDiskFactorMorphism_proj (j : J) :
    indexedDiskFactorMorphism u p q f hq ≫ (indexedProductDiskIso q hq).hom ≫
        Pi.π (fun j ↦ D[S j]) j = map (p (u j)) ≫ map (f j) := by
  rw [indexedProductDiskIso_hom_π]
  apply firstOrderInfinitesimals.hom_ext
  simp only [Category.assoc, map_ι, map_ι_assoc]
  exact indexedDiskReindex_ι_proj (id : J → J) legs q hq j

variable [HasProduct (fun i ↦ D[R i])] (hp : IsLimit (Fan.mk P p))

/-- The native disk comparison carries the selected carrier lift to `Pi.map'` of the
actual factor disk morphisms. The selector need not be bijective or have nonempty target. -/
@[reassoc]
theorem indexedProductDiskIso_factorMorphism :
    indexedDiskFactorMorphism u p q f hq ≫ (indexedProductDiskIso q hq).hom =
      (indexedProductDiskIso p hp).hom ≫ Pi.map' u (fun j ↦ map (f j)) := by
  apply Pi.hom_ext
  intro j
  simp only [Category.assoc, indexedDiskFactorMorphism_proj, Pi.map'_comp_π,
    indexedProductDiskIso_hom_π_assoc]

end Ring

section CommRing

variable [CommRingObj P] [CommRingObj Q] [∀ i, RingObj (R i)] [∀ j, RingObj (S j)]
  [∀ i, IsRingHom (p i)] [∀ j, IsRingHom (q j)] [∀ j, IsRingHom (f j)]
  [HasDisk[P]] [HasDisk[Q]] [∀ i, HasDisk[R i]] [∀ j, HasDisk[S j]]
  [HasProduct (fun i ↦ D[R i])] [HasProduct (fun j ↦ D[S j])]
  (hp : IsLimit (Fan.mk P p))

/-- Multiplying before selecting and mapping the disk factors agrees with multiplying the
images of the two disk inputs in the target carrier product. -/
@[reassoc]
theorem multiply_indexedProductDiskIso_factorMorphism :
    multiply P ≫ (indexedProductDiskIso p hp).hom ≫ Pi.map' u (fun j ↦ map (f j)) =
      (indexedDiskFactorMorphism u p q f hq ⊗ₘ indexedDiskFactorMorphism u p q f hq) ≫
        multiply Q ≫ (indexedProductDiskIso q hq).hom := by
  rw [← indexedProductDiskIso_factorMorphism u p q f hq hp]
  let := isRingHom_factorMorphismCarrierLift u p q f hq
  exact multiply_map_assoc (factorMorphismCarrierLift u p q f hq) _

end CommRing

end CategoryTheory.firstOrderInfinitesimals
