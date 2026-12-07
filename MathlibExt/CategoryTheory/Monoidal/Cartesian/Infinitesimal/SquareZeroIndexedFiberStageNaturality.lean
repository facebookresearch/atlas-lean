/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIndexedFactorFiber

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIndexedFactorFiber

/-!
# Stage naturality of selected disk fibers

Restricting a generalized point by precomposition also restricts its prescribed target.
The fiber equivalence and its inverse commute with this restriction.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped AddMonObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe v u i j

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {T U : C} {I : Type i} {J : Type j} {P Q : C} {R : I → C} {S : J → C}
  (sel : J → I) (p : ∀ i, P ⟶ R i) (q : ∀ j, Q ⟶ S j) (f : ∀ j, R (sel j) ⟶ S j)
  (hp : IsLimit (Fan.mk P p)) (hq : IsLimit (Fan.mk Q q))
  [RingObj P] [RingObj Q] [∀ i, RingObj (R i)] [∀ j, RingObj (S j)]
  [∀ i, IsRingHom (p i)] [∀ j, IsRingHom (q j)] [∀ j, IsRingHom (f j)]

local notation "HasDisk[" R "]" => HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)
local notation "D[" R "]" => firstOrderInfinitesimals R

variable [HasDisk[P]] [HasDisk[Q]] [∀ i, HasDisk[R i]] [∀ j, HasDisk[S j]]

local notation "m" => indexedDiskFactorMorphism sel p q f hq

/-- Precompose a point of the carrier-map fiber, also precomposing its target point. -/
def indexedDiskPostFiberPrecomp (h : U ⟶ T) (y : T ⟶ D[Q]) (x : {x : T ⟶ D[P] // x ≫ m = y}) :
    {x : U ⟶ D[P] // x ≫ m = h ≫ y} :=
  ⟨h ≫ x.val, (Category.assoc _ _ _).trans (congrArg (h ≫ ·) x.property)⟩

/-- Precompose the disk point at one source label and its prescribed target components. -/
def indexedDiskJointFiberPrecomp (h : U ⟶ T) (y : T ⟶ D[Q]) (i : I)
    (x : indexedDiskJointFiber sel q f y i) : indexedDiskJointFiber sel q f (h ≫ y) i := by
  refine ⟨h ≫ x.val, ?_⟩
  intro j e
  cases e
  exact (Category.assoc _ _ _).trans
    ((congrArg (h ≫ ·) (x.property j rfl)).trans (Category.assoc _ _ _).symm)

local notation "fiberEquiv[" point "]" => indexedDiskFactorFiberEquiv sel p q f hp hq point

/-- Reading the joint fiber coordinates commutes with stage precomposition. -/
theorem indexedDiskFactorFiberEquiv_precomp (h : U ⟶ T) (y : T ⟶ D[Q])
    (x : {x : T ⟶ D[P] // x ≫ m = y}) :
    fiberEquiv[h ≫ y] (indexedDiskPostFiberPrecomp sel p q f hq h y x) =
      fun i ↦ indexedDiskJointFiberPrecomp sel q f h y i (fiberEquiv[y] x i) := by
  funext i
  apply Subtype.ext
  exact Category.assoc h x.val (map (p i))

/-- Assembling the original disk fiber point also commutes with stage precomposition. -/
theorem indexedDiskFactorFiberEquiv_symm_precomp (h : U ⟶ T) (y : T ⟶ D[Q])
    (x : ∀ i, indexedDiskJointFiber sel q f y i) :
    (fiberEquiv[h ≫ y]).symm (fun i ↦ indexedDiskJointFiberPrecomp sel q f h y i (x i)) =
      indexedDiskPostFiberPrecomp sel p q f hq h y ((fiberEquiv[y]).symm x) := by
  apply (fiberEquiv[h ≫ y]).injective
  rw [Equiv.apply_symm_apply, indexedDiskFactorFiberEquiv_precomp]
  exact congrArg (fun z ↦ fun i ↦ indexedDiskJointFiberPrecomp sel q f h y i (z i))
    ((fiberEquiv[y]).apply_symm_apply x).symm

end CategoryTheory.firstOrderInfinitesimals
