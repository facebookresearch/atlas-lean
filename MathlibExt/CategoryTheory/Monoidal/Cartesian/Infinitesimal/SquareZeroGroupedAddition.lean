/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroFiniteAddition
public import Mathlib.Data.Fintype.BigOperators

/-!
# Grouping admitted finite disk sums

A family of individually admitted blocks can be flattened into its disk coordinates or
sent to its block sums. On this restricted source these two tuples have the same total
carrier sum. The outer admission domain pulled back to the source is also a pullback of
the flattened admission domain, and the actual partial outputs agree.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits MonoidalCategory
open scoped AddMonObj CommRingObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w x

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  {B : Type w} [Fintype B] [outerEq : DecidableEq B] {I : B → Type x}
  [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)]
  (inner : ∀ b, Fan (fun _ : I b ↦ firstOrderInfinitesimals R))
  [∀ b, HasPullback (finiteMixedSum R (inner b)) (0 : 𝟙_ C ⟶ R)]
  (admitted : Fan (fun b ↦ finiteAdditionDomain R (inner b)))
  {outer : Fan (fun _ : B ↦ firstOrderInfinitesimals R)}
  {flat : Fan (fun _ : Σ b, I b ↦ firstOrderInfinitesimals R)}
  (hout : IsLimit outer) (hflat : IsLimit flat)

/-- In an admitted block family, take the native sum of each block. -/
def groupDiskBlocks : admitted.pt ⟶ outer.pt :=
  Fan.IsLimit.lift hout (fun b ↦ admitted.proj b ≫ finiteAddition R (inner b))

/-- In an admitted block family, forget admission and retain all original coordinates. -/
def flattenDiskBlocks : admitted.pt ⟶ flat.pt :=
  Fan.IsLimit.lift hflat (fun i ↦ admitted.proj i.1 ≫ finiteAdditionInput R (inner i.1) ≫
    (inner i.1).proj i.2)

private theorem comp_finiteCarrierSum {J : Type*} [Fintype J]
    (c : Fan (fun _ : J ↦ firstOrderInfinitesimals R)) {T : C} (p : T ⟶ c.pt) :
    p ≫ finiteCarrierSum R c = ∑ j, (p ≫ c.proj j) ≫ ι R := by
  let precomp : (c.pt ⟶ R) →+ (T ⟶ R) :=
    { toFun := fun g ↦ p ≫ g
      map_zero' := by rw [AddMonObj.comp_zero]
      map_add' := fun _ _ ↦ AddMonObj.comp_add _ _ _ }
  exact (map_sum precomp (fun j ↦ c.proj j ≫ ι R) Finset.univ).trans
    (Finset.sum_congr rfl (fun _ _ ↦ (assoc _ _ _).symm))

omit outerEq in
/-- The sum of the block sums has the same carrier coordinate as the flattened sum. -/
theorem groupDiskBlocks_carrierSum :
    groupDiskBlocks R inner admitted hout ≫ finiteCarrierSum R outer =
      flattenDiskBlocks R inner admitted hflat ≫ finiteCarrierSum R flat := by
  rw [comp_finiteCarrierSum, comp_finiteCarrierSum, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  rw [groupDiskBlocks, Fan.IsLimit.fac, assoc, finiteAddition_ι, ← assoc, comp_finiteCarrierSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [flattenDiskBlocks, Fan.IsLimit.fac]
  simp only [assoc]

variable [HasPullback (finiteMixedSum R outer) (0 : 𝟙_ C ⟶ R)]
  [flatPB : HasPullback (finiteMixedSum R flat) (0 : 𝟙_ C ⟶ R)]
  [HasPullback (groupDiskBlocks R inner admitted hout) (finiteAdditionInput R outer)]

local notation "g" => groupDiskBlocks R inner admitted hout
local notation "f" => flattenDiskBlocks R inner admitted hflat
local notation "input" => finiteAdditionInput R outer
local notation "L" => pullback g input

omit flatPB in
private theorem groupedCarrierPullback :
    IsPullback (pullback.fst g input) (pullback.snd g input ≫ finiteAddition R outer)
      (f ≫ finiteCarrierSum R flat) (ι R) := by
  rw [← groupDiskBlocks_carrierSum R inner admitted hout hflat]
  exact (IsPullback.of_hasPullback g input).paste_vert (finiteAddition_isPullback R outer)

/-- From the restricted outer domain to the native flattened sum domain, retain the
flattened coordinates and the actual outer output. -/
@[no_expose]
def groupDiskBlocksToFlat : L ⟶ finiteAdditionDomain R flat :=
  (finiteAddition_isPullback R flat).lift (pullback.fst g input ≫ f)
    (pullback.snd g input ≫ finiteAddition R outer) (by
      rw [assoc, (groupedCarrierPullback R inner admitted hout hflat).w])

/-- The restricted outer domain is also the pullback of the native flattened admission
along the flattening of the individually admitted blocks. -/
theorem groupDiskBlocksToFlat_isPullback :
    IsPullback (pullback.fst g input) (groupDiskBlocksToFlat R inner admitted hout hflat)
      f (finiteAdditionInput R flat) :=
  (groupedCarrierPullback R inner admitted hout hflat).of_bot' (finiteAddition_isPullback R flat)

/-- On the restricted domain the actual outer sum and actual flattened sum agree. -/
theorem groupDiskBlocksToFlat_add :
    groupDiskBlocksToFlat R inner admitted hout hflat ≫ finiteAddition R flat =
      pullback.snd g input ≫ finiteAddition R outer :=
  (finiteAddition_isPullback R flat).lift_snd _ _ _

end CategoryTheory.firstOrderInfinitesimals
