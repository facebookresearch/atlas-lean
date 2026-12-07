/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIndexedProductFactorMorphism
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Image of a selected family of disk morphisms in types

When the selector repeats a source label, all target coordinates in that fiber must come
from one source disk point. A source label not used by the selector can be filled with zero.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped AddMonObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe v i j

variable {I : Type i} {J : Type j} {P Q : Type v} {R : I → Type v} {S : J → Type v}
  (u : J → I) (p : ∀ i, P ⟶ R i) (q : ∀ j, Q ⟶ S j) (f : ∀ j, R (u j) ⟶ S j)
  (hp : IsLimit (Fan.mk P p)) (hq : IsLimit (Fan.mk Q q))
  [RingObj P] [RingObj Q] [∀ i, RingObj (R i)] [∀ j, RingObj (S j)]
  [∀ i, IsRingHom (p i)] [∀ j, IsRingHom (q j)] [∀ j, IsRingHom (f j)]

local notation "HasDisk[" X "]" => HasEqualizer (𝟙 X * 𝟙 X) (0 : X ⟶ X)
local notation "D[" X "]" => firstOrderInfinitesimals X

variable [HasDisk[P]] [HasDisk[Q]] [∀ i, HasDisk[R i]] [∀ j, HasDisk[S j]]

include hp in
/-- A point of the target disk lies in the image of the actual selected factor map exactly
when each used source label has a single disk preimage for all its selected target factors. -/
theorem mem_range_indexedDiskFactorMorphism_iff (y : D[Q]) :
    y ∈ Set.range (indexedDiskFactorMorphism u p q f hq : D[P] → D[Q]) ↔
      ∀ i, (∃ j, u j = i) → ∃ x : D[R i], ∀ j (h : u j = i),
        map (f j) (cast (congrArg (fun k ↦ D[R k]) h.symm) x) = map (q j) y := by
  classical
  have hproj (z : D[P]) (j : J) :
      map (q j) (indexedDiskFactorMorphism u p q f hq z) = map (f j) (map (p (u j)) z) := by
    apply (mono_iff_injective (ι (S j))).mp inferInstance
    have h := indexedDiskReindex_ι_proj (id : J → J) (fun k ↦ p (u k) ≫ f k) q hq j
    change indexedDiskFactorMorphism u p q f hq ≫ ι Q ≫ q j = ι P ≫ p (u j) ≫ f j at h
    exact (ConcreteCategory.congr_hom (map_ι (q j)) _).trans
      ((ConcreteCategory.congr_hom h z).trans
        ((ConcreteCategory.congr_hom (map_ι (f j)) _).trans
          (congrArg (f j) (ConcreteCategory.congr_hom (map_ι (p (u j))) z))).symm)
  constructor
  · rintro ⟨z, rfl⟩ i _
    refine ⟨map (p i) z, ?_⟩
    intro j hj
    cases hj
    exact (hproj z j).symm
  · intro h
    let x (i : I) : D[R i] := if hi : ∃ j, u j = i then (h i hi).choose
      else zero (R i) PUnit.unit
    have hx (j : J) : map (f j) (x (u j)) = map (q j) y := by
      have hi : ∃ k, u k = u j := ⟨j, rfl⟩
      have he : map (f j) ((h (u j) hi).choose) = map (q j) y :=
        (h (u j) hi).choose_spec j rfl
      simpa only [x, dite_eq_left hi] using he
    let k (i : I) : PUnit.{v + 1} ⟶ D[R i] := ↾fun _ ↦ x i
    let r : PUnit.{v + 1} ⟶ P := hp.lift (Fan.mk _ (fun i ↦ k i ≫ ι (R i)))
    have hr (i : I) : r ≫ p i = k i ≫ ι (R i) := Fan.IsLimit.fac hp _ i
    have hr_sq : r * r = 0 := by
      apply Fan.IsLimit.hom_ext hp
      intro i
      change (r * r) ≫ p i = (0 : PUnit.{v + 1} ⟶ P) ≫ p i
      rw [MonObj.mul_comp, hr, AddMonObj.zero_comp]
      exact comp_ι_mul_comp_ι _ (k i)
    let s := lift r hr_sq
    let z := s PUnit.unit
    have hz (i : I) : map (p i) z = x i := by
      apply (mono_iff_injective (ι (R i))).mp inferInstance
      have hcoord := ConcreteCategory.congr_hom
        ((congrArg (· ≫ p i) (lift_ι r hr_sq)).trans (hr i)) PUnit.unit
      exact (ConcreteCategory.congr_hom (map_ι (p i)) z).trans hcoord
    refine ⟨z, ?_⟩
    apply (mono_iff_injective (ι Q)).mp inferInstance
    have he : (↾fun _ : PUnit.{v + 1} ↦ ι Q (indexedDiskFactorMorphism u p q f hq z)) =
        (↾fun _ : PUnit.{v + 1} ↦ ι Q y) := by
      apply Fan.IsLimit.hom_ext hq
      intro j
      apply ConcreteCategory.hom_ext
      intro t
      have hj := (hproj z j).trans ((congrArg (map (f j)) (hz (u j))).trans (hx j))
      exact (ConcreteCategory.congr_hom (map_ι (q j)) _).symm.trans
        ((congrArg (ι (S j)) hj).trans (ConcreteCategory.congr_hom (map_ι (q j)) y))
    exact ConcreteCategory.congr_hom he PUnit.unit

end CategoryTheory.firstOrderInfinitesimals
