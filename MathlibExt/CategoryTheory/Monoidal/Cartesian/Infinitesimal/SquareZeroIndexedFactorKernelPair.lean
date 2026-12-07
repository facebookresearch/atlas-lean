/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIndexedFactorSection
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Kernel pairs of selected square-zero disk factor maps

Two source points have the same image exactly when their two coordinates at each
source label have the same joint observation. The kernel pair can therefore be
assembled from the native kernel pairs of the joint observation maps.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped AddMonObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe v c i j

variable {C : Type c} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type i} {J : Type j} {R : I → C} {S : J → C}
  (sel : J → I) (f : ∀ j, R (sel j) ⟶ S j)
  [∀ i, RingObj (R i)] [∀ j, RingObj (S j)] [∀ j, IsRingHom (f j)]

local notation "HasDisk[" X "]" => HasEqualizer (𝟙 X * 𝟙 X) (0 : X ⟶ X)
local notation "D[" X "]" => firstOrderInfinitesimals X
local notation "occ[" i "]" => {j : J // sel j = i}
local notation "group[" i "]" => (fun j : occ[i] ↦ D[S (Subtype.val j)])

variable [∀ i, HasDisk[R i]] [∀ j, HasDisk[S j]]
  [∀ i : I, HasProduct (fun j : {j : J // sel j = i} ↦ D[S j.val])]

local notation "joint[" i "]" => indexedDiskJointMap sel f i

/-- At an unused label, the actual joint kernel pair is a product of two independent
copies of the source disk, with the original kernel pair projections. -/
@[no_expose] def indexedDiskJointKernelPairIsProductOfUnused (i : I) [HasPullback joint[i] joint[i]]
    (unused : ∀ j, sel j ≠ i) :
    IsLimit (BinaryFan.mk (pullback.fst joint[i] joint[i]) (pullback.snd joint[i] joint[i])) := by
  let compatible (s : BinaryFan D[R i] D[R i]) : s.fst ≫ joint[i] = s.snd ≫ joint[i] :=
    Pi.hom_ext _ _ (fun j ↦ (unused j.val j.property).elim)
  refine BinaryFan.isLimitMk (fun s ↦ pullback.lift s.fst s.snd (compatible s)) ?_ ?_ ?_
  · intro s
    exact pullback.lift_fst _ _ _
  · intro s
    exact pullback.lift_snd _ _ _
  · intro s m left right
    apply pullback.hom_ext
    · exact left.trans (pullback.lift_fst _ _ _).symm
    · exact right.trans (pullback.lift_snd _ _ _).symm

variable {P Q : C} (p : ∀ i, P ⟶ R i) (q : ∀ j, Q ⟶ S j)
  (hp : IsLimit (Fan.mk P p)) (hq : IsLimit (Fan.mk Q q))
  [RingObj P] [RingObj Q] [∀ i, IsRingHom (p i)] [∀ j, IsRingHom (q j)]
  [HasDisk[P]] [HasDisk[Q]]
  [sourceProduct : HasProduct (fun i : I ↦ D[R i])] [HasProduct (fun j : J ↦ D[S j])]

local notation "diskMap" => indexedDiskFactorMorphism sel p q f hq

omit sourceProduct in
private theorem sameObservation {T : C} (x y : T ⟶ D[P]) : x ≫ diskMap = y ≫ diskMap ↔
    ∀ i, (x ≫ map (p i)) ≫ joint[i] = (y ≫ map (p i)) ≫ joint[i] := by
  have proj (j : J) : diskMap ≫ map (q j) = map (p (sel j)) ≫ map (f j) := by
    rw [← indexedProductDiskIso_hom_π q hq j]
    exact indexedDiskFactorMorphism_proj sel p q f hq j
  constructor
  · intro h i
    apply Pi.hom_ext
    rintro ⟨j, e⟩
    cases e
    have co := congrArg (· ≫ map (q j)) h
    simpa only [indexedDiskJointMap, Category.assoc, Pi.lift_comp_π, eqToHom_refl,
      Category.id_comp, proj] using co
  · intro h
    apply (cancel_mono (indexedProductDiskIso q hq).hom).mp
    apply Pi.hom_ext
    intro j
    have co := congrArg (· ≫ Pi.π group[sel j] ⟨j, rfl⟩) (h (sel j))
    simpa only [indexedDiskJointMap, Category.assoc, Pi.lift_comp_π, eqToHom_refl,
      Category.id_comp, indexedProductDiskIso_hom_π, proj] using co

variable [∀ i : I, HasPullback (indexedDiskJointMap sel f i) (indexedDiskJointMap sel f i)]

local notation "pairs" => (fun i : I ↦ pullback joint[i] joint[i])
local notation "fst[" i "]" => pullback.fst joint[i] joint[i]
local notation "snd[" i "]" => pullback.snd joint[i] joint[i]

/-- The native kernel pair of the carrier-induced disk map is the product of the
kernel pairs of the joint observation maps. Each direction uses both original
projections; the inverse assembles their two families through the source disk comparison. -/
@[no_expose] def indexedDiskKernelPairIso
    [HasPullback (indexedDiskFactorMorphism sel p q f hq)
      (indexedDiskFactorMorphism sel p q f hq)]
    [HasProduct (fun i : I ↦
      pullback (indexedDiskJointMap sel f i) (indexedDiskJointMap sel f i))] :
    pullback diskMap diskMap ≅ ∏ᶜ pairs := by
  let srcIso := indexedProductDiskIso p hp
  let first : (∏ᶜ pairs) ⟶ D[P] :=
    Pi.lift (fun i ↦ Pi.π pairs i ≫ fst[i]) ≫ srcIso.inv
  let second : (∏ᶜ pairs) ⟶ D[P] :=
    Pi.lift (fun i ↦ Pi.π pairs i ≫ snd[i]) ≫ srcIso.inv
  have firstProj (i : I) : first ≫ map (p i) = Pi.π pairs i ≫ fst[i] := by
    rw [← indexedProductDiskIso_hom_π p hp i]
    change (_ ≫ srcIso.inv) ≫ srcIso.hom ≫ _ = _
    rw [Category.assoc, Iso.inv_hom_id_assoc, Pi.lift_comp_π]
  have secondProj (i : I) : second ≫ map (p i) = Pi.π pairs i ≫ snd[i] := by
    rw [← indexedProductDiskIso_hom_π p hp i]
    change (_ ≫ srcIso.inv) ≫ srcIso.hom ≫ _ = _
    rw [Category.assoc, Iso.inv_hom_id_assoc, Pi.lift_comp_π]
  have compatible (i : I) :
      (pullback.fst diskMap diskMap ≫ map (p i)) ≫ joint[i] =
      (pullback.snd diskMap diskMap ≫ map (p i)) ≫ joint[i] :=
    (sameObservation sel f p q hq _ _).mp pullback.condition i
  have equalImages : first ≫ diskMap = second ≫ diskMap := by
    apply (sameObservation sel f p q hq _ _).mpr
    intro i
    rw [firstProj, secondProj, Category.assoc, Category.assoc, pullback.condition]
  let forward : pullback diskMap diskMap ⟶ ∏ᶜ pairs := Pi.lift fun i ↦
    pullback.lift (pullback.fst diskMap diskMap ≫ map (p i))
      (pullback.snd diskMap diskMap ≫ map (p i)) (compatible i)
  let backward : (∏ᶜ pairs) ⟶ pullback diskMap diskMap :=
    pullback.lift first second equalImages
  have sourceExt {T : C} (u v : T ⟶ D[P]) (h : ∀ i, u ≫ map (p i) = v ≫ map (p i)) :
      u = v := by
    apply (cancel_mono srcIso.hom).mp
    apply Pi.hom_ext
    intro i
    simp only [Category.assoc]
    change u ≫ srcIso.hom ≫ Pi.π (fun i ↦ D[R i]) i =
      v ≫ srcIso.hom ≫ Pi.π (fun i ↦ D[R i]) i
    rw [show srcIso.hom ≫ Pi.π (fun i ↦ D[R i]) i = map (p i) from
      indexedProductDiskIso_hom_π p hp i]
    exact h i
  refine ⟨forward, backward, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.id_comp]
      change forward ≫ pullback.lift first second equalImages ≫ _ = _
      rw [pullback.lift_fst]
      apply sourceExt
      intro i
      simp only [Category.assoc, firstProj, forward, Pi.lift_comp_π_assoc, pullback.lift_fst]
    · rw [Category.assoc, Category.id_comp]
      change forward ≫ pullback.lift first second equalImages ≫ _ = _
      rw [pullback.lift_snd]
      apply sourceExt
      intro i
      simp only [Category.assoc, secondProj, forward, Pi.lift_comp_π_assoc, pullback.lift_snd]
  · apply Pi.hom_ext
    intro i
    apply pullback.hom_ext
    · simp only [Category.assoc, Category.id_comp, forward, Pi.lift_comp_π_assoc,
        pullback.lift_fst, backward, pullback.lift_fst_assoc, firstProj]
    · simp only [Category.assoc, Category.id_comp, forward, Pi.lift_comp_π_assoc,
        pullback.lift_snd, backward, pullback.lift_snd_assoc, secondProj]

variable [HasPullback (indexedDiskFactorMorphism sel p q f hq)
    (indexedDiskFactorMorphism sel p q f hq)]
  [HasProduct (fun i : I ↦ pullback (indexedDiskJointMap sel f i) (indexedDiskJointMap sel f i))]

local notation "comparison" => indexedDiskKernelPairIso sel f p q hp hq

/-- At each source label, the two original projections of the assembled kernel pair
recover the two projections of the chosen joint kernel pair. -/
theorem indexedDiskKernelPairIso_inv_projections (i : I) :
    ((comparison).inv ≫ pullback.fst diskMap diskMap ≫ map (p i) = Pi.π pairs i ≫ fst[i]) ∧
    ((comparison).inv ≫ pullback.snd diskMap diskMap ≫ map (p i) = Pi.π pairs i ≫ snd[i]) := by
  unfold indexedDiskKernelPairIso
  constructor <;>
    simp only [pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.assoc,
      ← indexedProductDiskIso_hom_π p hp i, Iso.inv_hom_id_assoc, Pi.lift_comp_π]

end CategoryTheory.firstOrderInfinitesimals
