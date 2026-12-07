/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideFactorFamily

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideFactorFamily

/-!
# Stage naturality of square-zero wide pullback descent

Precomposition restricts the common base and every block point, preserving the overlap
conditions. Restriction to blocks and gluing both commute with this operation.
-/

public noncomputable section

open CategoryTheory Limits
open scoped RingObj AddMonObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w z

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {K : Type z} {B T U : C} {R : I → C} [RingObj B] [∀ i, RingObj (R i)]
  (f : ∀ i, R i ⟶ B) [∀ i, IsRingHom (f i)]
  [HasEqualizer (𝟙 B * 𝟙 B) (0 : B ⟶ B)]
  [∀ i, HasEqualizer (𝟙 (R i) * 𝟙 (R i)) (0 : R i ⟶ R i)]
  (blocks : K → Set I)

local notation "D" => firstOrderInfinitesimals

variable
  [∀ a : K, HasWidePullback (D B) (fun i : blocks a ↦ D (R i.val))
    (fun i : blocks a ↦ map (f i.val))]
  [∀ a b : K, HasWidePullback (D B) (fun i : (blocks a ∩ blocks b : Set I) ↦ D (R i.val))
    (fun i : (blocks a ∩ blocks b : Set I) ↦ map (f i.val))]

/-- Restrict a compatible family along `r`, including its explicit common base point. -/
def diskWideFactorFamilyPrecomp (r : U ⟶ T) (d : DiskWideFactorFamilyData f blocks T) :
    DiskWideFactorFamilyData f blocks U where
  base := r ≫ d.base
  point a := r ≫ d.point a
  overBase a := (Category.assoc _ _ _).trans (congrArg (r ≫ ·) (d.overBase a))
  overlap a b := (Category.assoc _ _ _).trans
    ((congrArg (r ≫ ·) (d.overlap a b)).trans (Category.assoc _ _ _).symm)

variable [HasWidePullback (D B) (fun i : I ↦ D (R i)) (fun i : I ↦ map (f i))]
  (cover : ∀ i : I, ∃ a : K, i ∈ blocks a)

local notation "W" => widePullback (D B) (fun i : I ↦ D (R i)) (fun i : I ↦ map (f i))

/-- The original descent equivalence commutes with stage precomposition. -/
theorem diskWideFactorFamilyEquiv_precomp (r : U ⟶ T) (x : T ⟶ W) :
    diskWideFactorFamilyEquiv f blocks cover (r ≫ x) =
      diskWideFactorFamilyPrecomp f blocks r (diskWideFactorFamilyEquiv f blocks cover x) := by
  apply family_ext f blocks
  · exact Category.assoc r x _
  · funext a
    exact Category.assoc r x _

/-- The original gluing map commutes with stage precomposition. -/
theorem diskWideFactorFamilyEquiv_symm_precomp (r : U ⟶ T)
    (d : DiskWideFactorFamilyData f blocks T) :
    (diskWideFactorFamilyEquiv f blocks cover).symm (diskWideFactorFamilyPrecomp f blocks r d) =
      r ≫ (diskWideFactorFamilyEquiv f blocks cover).symm d := by
  apply (diskWideFactorFamilyEquiv f blocks cover).injective
  rw [Equiv.apply_symm_apply, diskWideFactorFamilyEquiv_precomp, Equiv.apply_symm_apply]

end CategoryTheory.firstOrderInfinitesimals
