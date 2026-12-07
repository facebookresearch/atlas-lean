/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroProductNaturality
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks

/-!
# Descent for a family of square-zero disk selections

At a generalized stage, points of a wide pullback of disks can be recovered from
points on covering blocks. The blocks agree over an explicit base point and on
their selected pairwise intersections. The base remains part of the data even
when the family of blocks is empty.
-/

@[expose] public noncomputable section

open CategoryTheory Limits
open scoped RingObj AddMonObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w z

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {K : Type z} {B : C} {R : I → C} [RingObj B] [∀ i, RingObj (R i)]
  (f : ∀ i, R i ⟶ B) [∀ i, IsRingHom (f i)]
  [HasEqualizer (𝟙 B * 𝟙 B) (0 : B ⟶ B)]
  [∀ i, HasEqualizer (𝟙 (R i) * 𝟙 (R i)) (0 : R i ⟶ R i)]
  (blocks : K → Set I)

local notation "D" => firstOrderInfinitesimals
local notation "full" => (fun i : I ↦ map (f i))
local notation "leg[" U "]" => (fun i : U ↦ map (f (Subtype.val i)))
local notation "W[" U "]" => widePullback (D B) (fun i : U ↦ D (R (Subtype.val i))) leg[U]
local notation "WL" => widePullback (D B) (fun i : I ↦ D (R i)) full
local notation "res[" a "," b "," e "]" =>
  WidePullback.lift (arrows := b) (WidePullback.base a)
    (fun i ↦ WidePullback.π a (e i)) (fun i ↦ WidePullback.π_arrow a (e i))
local notation "left[" U "," V "]" => Set.inclusion (Set.inter_subset_left (s := U) (t := V))
local notation "right[" U "," V "]" => Set.inclusion (Set.inter_subset_right (s := U) (t := V))
local notation "select[" U "]" => res[full, leg[U], (Subtype.val : U → I)]

/-- Local points with a common base and equal restrictions into the native wide disk
limit on every pairwise intersection. -/
structure DiskWideFactorFamilyData (T : C)
    [∀ a : K, HasWidePullback (D B) (fun i : blocks a ↦ D (R i.val)) leg[blocks a]]
    [∀ a b : K, HasWidePullback (D B) (fun i : (blocks a ∩ blocks b : Set I) ↦ D (R i.val))
      leg[(blocks a ∩ blocks b : Set I)]] where
  base : T ⟶ D B
  point : ∀ a : K, T ⟶ W[blocks a]
  overBase : ∀ a, point a ≫ WidePullback.base leg[blocks a] = base
  overlap : ∀ a b : K,
    point a ≫ res[leg[blocks a], leg[(blocks a ∩ blocks b : Set I)], left[blocks a, blocks b]] =
      point b ≫ res[leg[blocks b], leg[(blocks a ∩ blocks b : Set I)], right[blocks a, blocks b]]

variable
  [hBlock : ∀ a : K, HasWidePullback (firstOrderInfinitesimals B)
    (fun i : blocks a ↦ firstOrderInfinitesimals (R i.val)) (fun i : blocks a ↦ map (f i.val))]
  [hOverlap : ∀ a b : K, HasWidePullback (firstOrderInfinitesimals B)
    (fun i : (blocks a ∩ blocks b : Set I) ↦ firstOrderInfinitesimals (R i.val))
    (fun i : (blocks a ∩ blocks b : Set I) ↦ map (f i.val))]
  {T : C}

private theorem family_ext (x y : DiskWideFactorFamilyData f blocks T)
    (hb : x.base = y.base) (hp : x.point = y.point) : x = y := by
  cases x
  cases y
  cases hb
  cases hp
  rfl

variable
  [hFull : HasWidePullback (firstOrderInfinitesimals B)
    (fun i : I ↦ firstOrderInfinitesimals (R i)) (fun i : I ↦ map (f i))]

private def restrictPoints (x : T ⟶ WL) : DiskWideFactorFamilyData f blocks T where
  base := x ≫ WidePullback.base full
  point a := x ≫ select[blocks a]
  overBase a := by simp only [Category.assoc, WidePullback.lift_base]
  overlap a b := by
    apply WidePullback.hom_ext leg[(blocks a ∩ blocks b : Set I)]
    · intro i
      simp only [Category.assoc, WidePullback.lift_π]
    · simp only [Category.assoc, WidePullback.lift_base]

variable (cover : ∀ i : I, ∃ a : K, i ∈ blocks a)

private def glueLeg (d : DiskWideFactorFamilyData f blocks T) (i : I) : T ⟶ D (R i) :=
  d.point (cover i).choose ≫ WidePullback.π leg[blocks (cover i).choose] ⟨i, (cover i).choose_spec⟩

omit hFull in
private theorem glueLeg_eq (d : DiskWideFactorFamilyData f blocks T) (a : K) (i : blocks a) :
    glueLeg f blocks cover d i.val = d.point a ≫ WidePullback.π leg[blocks a] i := by
  let b := (cover i.val).choose
  let j : (blocks b ∩ blocks a : Set I) := ⟨i.val, (cover i.val).choose_spec, i.property⟩
  have h := congrArg (fun g ↦ g ≫ WidePullback.π leg[(blocks b ∩ blocks a : Set I)] j)
    (d.overlap b a)
  simpa only [glueLeg, b, j, Category.assoc, WidePullback.lift_π] using h

private def gluePoints (d : DiskWideFactorFamilyData f blocks T) : T ⟶ WL :=
  WidePullback.lift (arrows := full) d.base (glueLeg f blocks cover d) (fun i ↦ by
    simp only [glueLeg, Category.assoc, WidePullback.π_arrow, d.overBase])

/-- Generalized points of the actual full disk limit are equivalent to compatible
points on a covering family of blocks. The forward map restricts by native wide
pullback selection, and the inverse uses the native wide pullback lift. -/
@[no_expose] def diskWideFactorFamilyEquiv : (T ⟶ WL) ≃ DiskWideFactorFamilyData f blocks T where
  toFun := restrictPoints f blocks
  invFun := gluePoints f blocks cover
  left_inv x := by
    apply WidePullback.hom_ext full
    · intro i
      simp only [gluePoints, WidePullback.lift_π, glueLeg, restrictPoints,
        Category.assoc, WidePullback.lift_π]
    · simp only [gluePoints, WidePullback.lift_base, restrictPoints]
  right_inv d := by
    have hb : (restrictPoints f blocks (gluePoints f blocks cover d)).base = d.base :=
      WidePullback.lift_base _ _ _ _
    have hp (a : K) : (restrictPoints f blocks (gluePoints f blocks cover d)).point a =
        d.point a := by
      apply WidePullback.hom_ext leg[blocks a]
      · intro i
        exact (by
          simp only [restrictPoints, Category.assoc, WidePullback.lift_π, gluePoints]
          exact glueLeg_eq f blocks cover d a i)
      · simpa only [restrictPoints, Category.assoc, WidePullback.lift_base, gluePoints] using
          (d.overBase a).symm
    exact family_ext f blocks _ _ hb (funext hp)

/-- The block component of descent is the native selection to that block. -/
theorem diskWideFactorFamilyEquiv_point (x : T ⟶ WL) (a : K) :
    (diskWideFactorFamilyEquiv f blocks cover x).point a = x ≫ select[blocks a] := by
  unfold diskWideFactorFamilyEquiv restrictPoints
  rfl

/-- The inverse descent map lifts the supplied base point, including for an empty family. -/
theorem diskWideFactorFamilyEquiv_symm_base (d : DiskWideFactorFamilyData f blocks T) :
    (diskWideFactorFamilyEquiv f blocks cover).symm d ≫ WidePullback.base full = d.base :=
  WidePullback.lift_base _ _ _ _

end CategoryTheory.firstOrderInfinitesimals
