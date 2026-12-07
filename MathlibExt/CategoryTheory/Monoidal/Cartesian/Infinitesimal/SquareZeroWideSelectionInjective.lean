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
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Injectivity of factor selection on wide pullbacks of disks

A forgotten factor cannot distinguish two lifts over a base attained by the
source if the selection is injective. Conversely, uniqueness in these fibers
recovers the forgotten legs; uniqueness at other bases is not needed.
-/

public section

open CategoryTheory Limits MonoidalCategory
open scoped RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe v u w

variable {I : Type u} {J : Type w} {B : Type v} {R : I → Type v}
  (sel : J → I) (f : ∀ i, R i ⟶ B)
  [RingObj B] [∀ i, RingObj (R i)] [∀ i, IsRingHom (f i)]

local notation "HasDisk[" X "]" => HasEqualizer (𝟙 X * 𝟙 X) (0 : X ⟶ X)
local notation "D[" X "]" => firstOrderInfinitesimals X
local notation "arrows[" fs "]" => (fun i ↦ map (fs i))

variable [HasDisk[B]] [∀ i, HasDisk[R i]]
  [HasWidePullback D[B] (fun i ↦ D[R i]) arrows[f]]
  [HasWidePullback D[B] (fun j ↦ D[R (sel j)]) arrows[fun j ↦ f (sel j)]]

local notation "selected[" s "," fs "]" => (fun j ↦ map (fs (s j)))
local notation "Src[" fs "]" => widePullback D[B] (fun i ↦ D[R i]) arrows[fs]
local notation "Tgt[" s "," fs "]" => widePullback D[B] (fun j ↦ D[R (s j)]) selected[s, fs]
local notation "selectMap[" s "," fs "]" =>
  WidePullback.lift (arrows := selected[s, fs]) (WidePullback.base arrows[fs])
    (fun j ↦ WidePullback.π arrows[fs] (s j)) (fun j ↦ WidePullback.π_arrow arrows[fs] (s j))

/-- The native wide pullback selection on disks is injective iff each omitted
factor's disk fiber over the base of every actual source point is a subsingleton. -/
theorem injective_diskWidePullbackSelect_iff :
    Function.Injective (selectMap[sel, f]) ↔
      ∀ (x : Src[f]) (i : I), (∀ j, sel j ≠ i) →
        Subsingleton {z : D[R i] // map (f i) z = WidePullback.base arrows[f] x} := by
  let base : Src[f] ⟶ D[B] := WidePullback.base arrows[f]
  let leg (i : I) : Src[f] ⟶ D[R i] := WidePullback.π arrows[f] i
  let targetBase : Tgt[sel, f] ⟶ D[B] := WidePullback.base selected[sel, f]
  let targetLeg (j : J) : Tgt[sel, f] ⟶ D[R (sel j)] := WidePullback.π selected[sel, f] j
  let select : Src[f] ⟶ Tgt[sel, f] := selectMap[sel, f]
  change Function.Injective select ↔
    ∀ (x : Src[f]) (i : I), (∀ j, sel j ≠ i) → Subsingleton {z : D[R i] // map (f i) z = base x}
  have sel_base : select ≫ targetBase = base := WidePullback.lift_base _ _ _ _
  have sel_leg (j : J) : select ≫ targetLeg j = leg (sel j) := WidePullback.lift_π _ _ _ _ j
  have over_base (x : Src[f]) (i : I) : map (f i) (leg i x) = base x :=
    ConcreteCategory.congr_hom (WidePullback.π_arrow arrows[f] i) x
  constructor
  · intro hinj x i omitted
    classical
    have same (z : {z : D[R i] // map (f i) z = base x}) : z.val = leg i x := by
      let value (l : I) : D[R l] :=
        if h : i = l then cast (congrArg (fun index ↦ D[R index]) h) z.val else leg l x
      have cast_base {l : I} (h : i = l) :
          map (f l) (cast (congrArg (fun index ↦ D[R index]) h) z.val) = base x := by
        cases h
        exact z.property
      have value_base (l : I) : map (f l) (value l) = base x := by
        unfold value
        split
        · rename_i h
          exact cast_base h
        · exact over_base x l
      have value_at_sel (j : J) : value (sel j) = leg (sel j) x := by
        unfold value
        rw [dite_eq_right (Ne.symm (omitted j))]
      have value_at_i : value i = z.val := by
        unfold value
        rw [dite_eq_left rfl]
        rfl
      let a : PUnit.{v + 1} ⟶ D[B] := ↾fun _ ↦ base x
      let k (l : I) : PUnit.{v + 1} ⟶ D[R l] := ↾fun _ ↦ value l
      have hk (l : I) : k l ≫ map (f l) = a :=
        ConcreteCategory.hom_ext _ _ (fun _ ↦ value_base l)
      let lifted := WidePullback.lift (arrows := arrows[f]) a k hk
      have lifted_base : lifted ≫ base = a := WidePullback.lift_base _ a k hk
      have lifted_leg (l : I) : lifted ≫ leg l = k l := WidePullback.lift_π _ a k hk l
      have h : lifted ≫ select = (↾fun _ : PUnit.{v + 1} ↦ select x) := by
        apply WidePullback.hom_ext selected[sel, f]
        · intro j
          change (lifted ≫ select) ≫ targetLeg j = _
          rw [Category.assoc, sel_leg, lifted_leg]
          exact ConcreteCategory.hom_ext _ _ (fun _ ↦
            (value_at_sel j).trans (ConcreteCategory.congr_hom (sel_leg j) x).symm)
        · change (lifted ≫ select) ≫ targetBase = _
          rw [Category.assoc, sel_base, lifted_base]
          exact ConcreteCategory.hom_ext _ _ (fun _ ↦ (ConcreteCategory.congr_hom sel_base x).symm)
      have hx : lifted PUnit.unit = x := hinj (ConcreteCategory.congr_hom h PUnit.unit)
      have read : leg i (lifted PUnit.unit) = value i :=
        ConcreteCategory.congr_hom (lifted_leg i) PUnit.unit
      rw [hx, value_at_i] at read
      exact read.symm
    exact ⟨fun z z' ↦ Subtype.ext ((same z).trans (same z').symm)⟩
  · intro fibers x y hxy
    have base_eq : base x = base y :=
      (ConcreteCategory.congr_hom sel_base x).symm.trans
        ((congrArg (fun z ↦ targetBase z) hxy).trans (ConcreteCategory.congr_hom sel_base y))
    have leg_eq (i : I) : leg i x = leg i y := by
      by_cases hi : ∃ j, sel j = i
      · obtain ⟨j, rfl⟩ := hi
        exact (ConcreteCategory.congr_hom (sel_leg j) x).symm.trans
          ((congrArg (fun z ↦ targetLeg j z) hxy).trans (ConcreteCategory.congr_hom (sel_leg j) y))
      · let z : {z : D[R i] // map (f i) z = base x} := ⟨leg i x, over_base x i⟩
        let z' : {z : D[R i] // map (f i) z = base x} :=
          ⟨leg i y, (over_base y i).trans base_eq.symm⟩
        exact congrArg Subtype.val ((fibers x i (fun j hj ↦ hi ⟨j, hj⟩)).allEq z z')
    have h : (↾fun _ : PUnit.{v + 1} ↦ x) = (↾fun _ ↦ y) := by
      apply WidePullback.hom_ext arrows[f]
      · intro i
        exact ConcreteCategory.hom_ext _ _ (fun _ ↦ leg_eq i)
      · exact ConcreteCategory.hom_ext _ _ (fun _ ↦ base_eq)
    exact ConcreteCategory.congr_hom h PUnit.unit

end CategoryTheory.firstOrderInfinitesimals
