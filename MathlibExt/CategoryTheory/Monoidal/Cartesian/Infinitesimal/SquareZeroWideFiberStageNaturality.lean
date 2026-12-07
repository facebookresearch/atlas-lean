/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackFiber

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackFiber

/-!
# Stage naturality of the wide disk base fiber equivalence

Precomposition restricts both the disk point and its prescribed base point. The original
wide pullback fiber equivalence respects this operation in both directions.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {T U B : C} [RingObj B]

local notation "HasDisk[" X "]" => HasEqualizer (𝟙 X * 𝟙 X) (0 : X ⟶ X)
local notation "D[" X "]" => firstOrderInfinitesimals X

variable [HasDisk[B]]

/-- Precomposition restricts a disk lift over `a` to a disk lift over `r ≫ a`. -/
def diskBaseFiberPrecomp {X : C} [RingObj X] [HasDisk[X]]
    (g : X ⟶ B) [IsRingHom g] (r : U ⟶ T) (a : T ⟶ D[B])
    (x : {x : T ⟶ D[X] // x ≫ map g = a}) : {x : U ⟶ D[X] // x ≫ map g = r ≫ a} :=
  ⟨r ≫ x.val, (Category.assoc _ _ _).trans (congrArg (r ≫ ·) x.property)⟩

variable {J : Type w} {P : C} {R : J → C} [RingObj P] [∀ j, RingObj (R j)]
  [HasDisk[P]] [∀ j, HasDisk[R j]]
  {f : ∀ j, R j ⟶ B} [∀ j, IsRingHom (f j)]
  [HasWidePullback D[B] (fun j ↦ D[R j]) (fun j ↦ map (f j))]
  {b : P ⟶ B} {p : ∀ j, P ⟶ R j} [IsRingHom b] [∀ j, IsRingHom (p j)]
  (hp : ∀ j, p j ≫ f j = b) (lim : IsLimit (WidePullbackCone.mk b p hp))

/-- The original base fiber equivalence reads the restricted factor disk points over the
restricted base point. -/
theorem diskWidePullbackFiberEquiv_precomp (r : U ⟶ T) (a : T ⟶ D[B])
    (x : {x : T ⟶ D[P] // x ≫ map b = a}) :
    diskWidePullbackFiberEquiv hp lim (r ≫ a) (diskBaseFiberPrecomp b r a x) =
      fun j ↦ diskBaseFiberPrecomp (f j) r a (diskWidePullbackFiberEquiv hp lim a x j) := by
  funext j
  apply Subtype.ext
  exact Category.assoc r x.val _

/-- The original inverse fiber equivalence assembles the restricted family over the
restricted base point. -/
theorem diskWidePullbackFiberEquiv_symm_precomp (r : U ⟶ T) (a : T ⟶ D[B])
    (y : ∀ j, {y : T ⟶ D[R j] // y ≫ map (f j) = a}) :
    (diskWidePullbackFiberEquiv hp lim (r ≫ a)).symm
        (fun j ↦ diskBaseFiberPrecomp (f j) r a (y j)) =
      diskBaseFiberPrecomp b r a ((diskWidePullbackFiberEquiv hp lim a).symm y) := by
  apply (diskWidePullbackFiberEquiv hp lim (r ≫ a)).injective
  rw [Equiv.apply_symm_apply, diskWidePullbackFiberEquiv_precomp]
  exact congrArg (fun z ↦ fun j ↦ diskBaseFiberPrecomp (f j) r a (z j))
    ((diskWidePullbackFiberEquiv hp lim a).apply_symm_apply y).symm

end CategoryTheory.firstOrderInfinitesimals
