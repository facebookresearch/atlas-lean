/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroProduct
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The addition domain of the square-zero disk

For a pair of disk coordinates `x,y`, the square of the carrier sum is `xy + xy`.
The domain of disk addition is the pullback of zero along the double of the native
product coordinate. With this pullback supplied, the induced addition and the
inclusion of the domain form a pullback of the disk inclusion along the carrier sum.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst snd toUnit toUnit_unique)
open scoped AddMonObj CommRingObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]

local notation "D" => firstOrderInfinitesimals R

/-- The sum of the two disk coordinates in the carrier, before factoring through the disk. -/
def carrierSum : D ⊗ D ⟶ R := (fst D D ≫ ι R) + (snd D D ≫ ι R)

/-- Double the coordinate of the actual native disk product in the generalized-element ring. -/
def doubledProductCoord : D ⊗ D ⟶ R := (multiply R ≫ ι R) + (multiply R ≫ ι R)

/-- At every stage, squaring the actual carrier sum gives the double of the product coordinate. -/
theorem comp_carrierSum_mul_self {T : C} (p : T ⟶ D ⊗ D) :
    (p ≫ carrierSum R) * (p ≫ carrierSum R) = p ≫ doubledProductCoord R := by
  have hx : (p ≫ fst D D ≫ ι R) * (p ≫ fst D D ≫ ι R) = 0 := by
    simpa only [Category.assoc] using comp_ι_mul_comp_ι R (p ≫ fst D D)
  have hy : (p ≫ snd D D ≫ ι R) * (p ≫ snd D D ≫ ι R) = 0 := by
    simpa only [Category.assoc] using comp_ι_mul_comp_ι R (p ≫ snd D D)
  have hprod : p ≫ multiply R ≫ ι R =
      (p ≫ fst D D ≫ ι R) * (p ≫ snd D D ≫ ι R) := by
    rw [multiply_ι, MonObj.comp_mul]
  have hc : (p ≫ snd D D ≫ ι R) * (p ≫ fst D D ≫ ι R) =
      (p ≫ fst D D ≫ ι R) * (p ≫ snd D D ≫ ι R) := mul_comm _ _
  simp only [carrierSum, doubledProductCoord, AddMonObj.comp_add, hprod,
    add_mul, mul_add, hx, hy, hc, zero_add, add_zero]

/-- The carrier sum of a generalized disk pair has a unique disk lift exactly when
its doubled native product coordinate vanishes. -/
theorem existsUnique_diskSum_iff {T : C} (p : T ⟶ D ⊗ D) :
    (∃! z : T ⟶ D, z ≫ ι R = p ≫ carrierSum R) ↔ p ≫ doubledProductCoord R = 0 := by
  rw [existsUnique_lift_iff, comp_carrierSum_mul_self]

variable [HasPullback (doubledProductCoord R) (0 : 𝟙_ C ⟶ R)]

/-- The addition domain is the native zero fibre of the doubled product coordinate. -/
abbrev additionDomain := pullback (doubledProductCoord R) (0 : 𝟙_ C ⟶ R)

local notation "P" => additionDomain R
local notation "p₁" => pullback.fst (doubledProductCoord R) (0 : 𝟙_ C ⟶ R)

/-- The carrier sum on the addition domain factors through the actual disk equalizer. -/
def additionDomainAdd : P ⟶ D :=
  firstOrderInfinitesimals.lift (p₁ ≫ carrierSum R) (by
    rw [comp_carrierSum_mul_self, pullback.condition, AddMonObj.comp_zero])

/-- The induced disk addition has precisely the native carrier sum as its coordinate. -/
@[reassoc]
theorem additionDomainAdd_ι : additionDomainAdd R ≫ ι R = p₁ ≫ carrierSum R := by
  simp only [additionDomainAdd, lift_ι]

/-- The zero fibre of the double is also the pullback of the disk along the carrier sum.
In particular, its inclusion and its induced addition have the usual pullback property. -/
theorem additionDomain_isPullback : IsPullback p₁ (additionDomainAdd R) (carrierSum R) (ι R) := by
  let liftCone (s : PullbackCone (carrierSum R) (ι R)) : s.pt ⟶ P :=
    pullback.lift s.fst (toUnit s.pt) (by
      rw [AddMonObj.comp_zero, ← comp_carrierSum_mul_self, s.condition]
      exact comp_ι_mul_comp_ι R s.snd)
  have hleft (s : PullbackCone (carrierSum R) (ι R)) : liftCone s ≫ p₁ = s.fst :=
    pullback.lift_fst _ _ _
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (additionDomainAdd_ι R).symm
    liftCone hleft ?_ ?_)
  · intro s
    apply firstOrderInfinitesimals.hom_ext
    rw [Category.assoc, additionDomainAdd_ι, ← Category.assoc, hleft, s.condition]
  · intro s m hm _
    apply pullback.hom_ext
    · exact hm.trans (hleft s).symm
    · exact toUnit_unique _ _

end CategoryTheory.firstOrderInfinitesimals
