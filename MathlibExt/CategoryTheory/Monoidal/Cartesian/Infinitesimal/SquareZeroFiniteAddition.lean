/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZero
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The admission domain for a finite sum of disk coordinates

The square of the carrier sum is the sum of its ordered mixed terms, since the diagonal
terms vanish. Only the sum of the mixed terms has to vanish, not each mixed term. The
zero fibre of that sum is the universal domain on which the carrier sum lifts to the disk.
The empty family has zero carrier sum and zero mixed sum.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit toUnit_unique)
open scoped AddMonObj CommRingObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  {I : Type w} [Fintype I] (c : Fan (fun _ : I ↦ firstOrderInfinitesimals R))

local notation "D" => firstOrderInfinitesimals R

/-- The sum in the carrier ring of the coordinates of the supplied fan of disks. -/
def finiteCarrierSum : c.pt ⟶ R := ∑ i, c.proj i ≫ ι R

variable [DecidableEq I]

/-- The ordered mixed terms of the square, with the diagonal omitted. -/
def finiteMixedSum : c.pt ⟶ R :=
  ∑ i, ∑ j, if i = j then 0 else (c.proj i ≫ ι R) * (c.proj j ≫ ι R)

/-- Squaring the finite carrier sum discards the diagonal terms. -/
theorem finiteCarrierSum_mul_self :
    finiteCarrierSum R c * finiteCarrierSum R c = finiteMixedSum R c := by
  rw [finiteCarrierSum, Fintype.sum_mul_sum, finiteMixedSum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split
  · rename_i h
    subst j
    exact comp_ι_mul_comp_ι R (c.proj i)
  · rfl

/-- The same square identity after restricting the supplied fan to any stage. -/
theorem comp_finiteCarrierSum_mul_self {T : C} (p : T ⟶ c.pt) :
    (p ≫ finiteCarrierSum R c) * (p ≫ finiteCarrierSum R c) = p ≫ finiteMixedSum R c := by
  rw [← MonObj.comp_mul, finiteCarrierSum_mul_self]

/-- A finite carrier sum lifts uniquely to the disk exactly when its mixed sum vanishes. -/
theorem existsUnique_finiteDiskSum_iff {T : C} (p : T ⟶ c.pt) :
    (∃! z : T ⟶ D, z ≫ ι R = p ≫ finiteCarrierSum R c) ↔ p ≫ finiteMixedSum R c = 0 := by
  rw [existsUnique_lift_iff, comp_finiteCarrierSum_mul_self]

variable [HasPullback (finiteMixedSum R c) (0 : 𝟙_ C ⟶ R)]

/-- The native domain of finite disk addition is the zero fibre of the mixed sum. -/
abbrev finiteAdditionDomain : C := pullback (finiteMixedSum R c) (0 : 𝟙_ C ⟶ R)

/-- The projection from the admission domain to the original fan vertex. -/
abbrev finiteAdditionInput : finiteAdditionDomain R c ⟶ c.pt :=
  pullback.fst (finiteMixedSum R c) (0 : 𝟙_ C ⟶ R)

/-- The carrier sum factors through the disk on its admission domain. -/
def finiteAddition : finiteAdditionDomain R c ⟶ D :=
  firstOrderInfinitesimals.lift (finiteAdditionInput R c ≫ finiteCarrierSum R c) (by
    rw [comp_finiteCarrierSum_mul_self, pullback.condition, AddMonObj.comp_zero])

/-- The induced addition reads as the actual sum of the input coordinates. -/
@[reassoc]
theorem finiteAddition_ι :
    finiteAddition R c ≫ ι R = finiteAdditionInput R c ≫ finiteCarrierSum R c :=
  lift_ι _ _

/-- The mixed-sum zero fibre is the pullback of the disk inclusion along the carrier sum. -/
theorem finiteAddition_isPullback :
    IsPullback (finiteAdditionInput R c) (finiteAddition R c) (finiteCarrierSum R c) (ι R) := by
  let liftCone (s : PullbackCone (finiteCarrierSum R c) (ι R)) : s.pt ⟶ finiteAdditionDomain R c :=
    pullback.lift s.fst (toUnit s.pt) (by
      rw [AddMonObj.comp_zero, ← comp_finiteCarrierSum_mul_self, s.condition]
      exact comp_ι_mul_comp_ι R s.snd)
  have hleft (s : PullbackCone (finiteCarrierSum R c) (ι R)) :
      liftCone s ≫ finiteAdditionInput R c = s.fst := pullback.lift_fst _ _ _
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (finiteAddition_ι R c).symm
    liftCone hleft ?_ ?_)
  · intro s
    apply firstOrderInfinitesimals.hom_ext
    rw [Category.assoc, finiteAddition_ι, ← Category.assoc, hleft, s.condition]
  · intro s m hm _
    apply pullback.hom_ext
    · exact hm.trans (hleft s).symm
    · exact toUnit_unique _ _

end CategoryTheory.firstOrderInfinitesimals
