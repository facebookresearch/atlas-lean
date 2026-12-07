/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIndexedProductFactorMorphism

/-!
# Sections of selected factor maps on square-zero disks

A section must lift the observations of each used source label simultaneously.
The grouped target for a label is the product over all occurrences of that label.
Unused source factors can be filled by their distinguished zero disks.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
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

/-- The disk map at one source label, with all its selected observations as product legs. -/
def indexedDiskJointMap (i : I) [HasProduct (fun j : {j : J // sel j = i} ↦ D[S j.val])] :
    D[R i] ⟶ ∏ᶜ group[i] :=
  Pi.lift fun j ↦ eqToHom (congrArg (fun k ↦ D[R k]) j.property.symm) ≫ map (f j.val)

variable {P Q : C} (p : ∀ i, P ⟶ R i) (q : ∀ j, Q ⟶ S j)
  (hp : IsLimit (Fan.mk P p)) (hq : IsLimit (Fan.mk Q q))
  [RingObj P] [RingObj Q] [∀ i, IsRingHom (p i)] [∀ j, IsRingHom (q j)]
  [HasDisk[P]] [HasDisk[Q]]
  [HasProduct (fun i : I ↦ D[R i])] [HasProduct (fun j : J ↦ D[S j])]
  [∀ i : I, HasProduct (fun j : {j : J // sel j = i} ↦ D[S j.val])]

include hp in
/-- The carrier-induced map admits a section exactly when the joint disk map of each
used source label admits a section. Individual observations may split without admitting a
joint section. The products here are the specified disk products. -/
theorem isSplitEpi_indexedDiskFactorMorphism_iff :
    IsSplitEpi (indexedDiskFactorMorphism sel p q f hq) ↔
      ∀ i, (∃ j, sel j = i) → IsSplitEpi (indexedDiskJointMap sel f i) := by
  classical
  let isoP := indexedProductDiskIso p hp
  let isoQ := indexedProductDiskIso q hq
  let diskMap := indexedDiskFactorMorphism sel p q f hq
  have targetProj (j : J) : isoQ.hom ≫ Pi.π (fun j ↦ D[S j]) j = map (q j) :=
    indexedProductDiskIso_hom_π q hq j
  have factor (j : J) : diskMap ≫ map (q j) = map (p (sel j)) ≫ map (f j) := by
    rw [← targetProj]
    exact indexedDiskFactorMorphism_proj sel p q f hq j
  constructor
  · rintro ⟨⟨splitting⟩⟩ i _
    let pad (j : J) : (∏ᶜ group[i]) ⟶ D[S j] :=
      if e : sel j = i then Pi.π group[i] ⟨j, e⟩ else toUnit _ ≫ zero (S j)
    let extend := Pi.lift pad ≫ isoQ.inv
    have extension (j : occ[i]) : extend ≫ map (q j.val) = Pi.π group[i] j := by
      change (Pi.lift pad ≫ isoQ.inv) ≫ map (q j.val) = _
      rw [← targetProj, Category.assoc, Iso.inv_hom_id_assoc, Pi.lift_comp_π]
      exact dite_eq_left j.property
    refine IsSplitEpi.mk' ⟨extend ≫ splitting.section_ ≫ map (p i), ?_⟩
    apply Pi.hom_ext
    rintro ⟨j, e⟩
    cases e
    simp only [indexedDiskJointMap, Category.assoc, Pi.lift_comp_π, eqToHom_refl,
      Category.id_comp]
    rw [← factor, splitting.id_assoc]
    exact extension ⟨j, rfl⟩
  · intro sections
    let gather (i : I) : D[Q] ⟶ ∏ᶜ group[i] := Pi.lift fun j ↦ map (q j.val)
    let component (i : I) : D[Q] ⟶ D[R i] :=
      if used : ∃ j, sel j = i then gather i ≫ (sections i used).exists_splitEpi.some.section_
      else toUnit _ ≫ zero (R i)
    let assemble := Pi.lift component ≫ isoP.inv
    have assembly (i : I) : assemble ≫ map (p i) = component i := by
      rw [← indexedProductDiskIso_hom_π p hp i]
      change (Pi.lift component ≫ isoP.inv) ≫ isoP.hom ≫ _ = _
      rw [Category.assoc, Iso.inv_hom_id_assoc, Pi.lift_comp_π]
    refine IsSplitEpi.mk' ⟨assemble, ?_⟩
    apply (cancel_mono isoQ.hom).mp
    apply Pi.hom_ext
    intro j
    simp only [Category.assoc, targetProj, Category.id_comp]
    change assemble ≫ diskMap ≫ map (q j) = map (q j)
    rw [factor, ← Category.assoc, assembly]
    let used : ∃ k, sel k = sel j := ⟨j, rfl⟩
    let localSection := (sections (sel j) used).exists_splitEpi.some
    have joint := congrArg (fun m ↦ m ≫ Pi.π group[sel j] ⟨j, rfl⟩) localSection.id
    simp only [indexedDiskJointMap, Category.assoc, Pi.lift_comp_π, eqToHom_refl,
      Category.id_comp] at joint
    dsimp only [component]
    rw [dite_eq_left used]
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun m ↦ gather (sel j) ≫ m) joint).trans
        (Pi.lift_comp_π (fun k : occ[sel j] ↦ map (q k.val)) ⟨j, rfl⟩))

end CategoryTheory.firstOrderInfinitesimals
