/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroProductNaturality

/-!
# Monicity of fixed-base selection on wide pullbacks of disks

An omitted factor can vary independently over the base of any actual generalized
point of the source. Fibers over base points with no lift to the source impose no
condition on the selector.
-/

public section

open CategoryTheory Limits
open scoped RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w x

variable {C : Type u} [Category.{v} C] {I : Type w} {J : Type x}

local notation "selected[" u "," f "]" => (fun j ↦ f (u j))
local notation "selectMap[" u "," f "]" =>
  (WidePullback.lift (arrows := selected[u, f]) (WidePullback.base f)
    (fun j ↦ WidePullback.π f (u j)) (fun j ↦ WidePullback.π_arrow f (u j)))

private theorem wideSelection_mono_iff {B : C} {R : I → C}
    (u : J → I) (f : ∀ i, R i ⟶ B)
    [HasWidePullback B R f]
    [HasWidePullback B (fun j ↦ R (u j)) (fun j ↦ f (u j))] :
    Mono selectMap[u, f] ↔
      ∀ (T : C) (p : T ⟶ widePullback B R f) (i : I), (∀ j, u j ≠ i) →
        Subsingleton {q : T ⟶ R i // q ≫ f i = p ≫ WidePullback.base f} := by
  let base := WidePullback.base f
  let leg := WidePullback.π f
  let targetBase := WidePullback.base selected[u, f]
  let targetLeg := WidePullback.π selected[u, f]
  let choose := selectMap[u, f]
  have choose_base : choose ≫ targetBase = base := WidePullback.lift_base _ _ _ _
  have choose_leg (j : J) : choose ≫ targetLeg j = leg (u j) :=
    WidePullback.lift_π _ _ _ _ j
  have over_base {T : C} (p : T ⟶ widePullback B R f) (i : I) :
      (p ≫ leg i) ≫ f i = p ≫ base :=
    (Category.assoc _ _ _).trans (congrArg (p ≫ ·) (WidePullback.π_arrow f i))
  constructor
  · intro mono T p i omitted
    let : Mono choose := mono
    classical
    have same (q : {q : T ⟶ R i // q ≫ f i = p ≫ base}) : q.val = p ≫ leg i := by
      let value (l : I) : T ⟶ R l :=
        if h : i = l then cast (congrArg (fun k ↦ T ⟶ R k) h) q.val else p ≫ leg l
      have value_base (l : I) : value l ≫ f l = p ≫ base := by
        unfold value
        split
        · rename_i h
          cases h
          exact q.property
        · exact over_base p l
      let modified := WidePullback.lift (arrows := f) (p ≫ base) value value_base
      have modified_base : modified ≫ base = p ≫ base := WidePullback.lift_base _ _ _ _
      have modified_leg (l : I) : modified ≫ leg l = value l :=
        WidePullback.lift_π _ _ _ _ l
      have eq_path : modified ≫ choose = p ≫ choose := by
        apply WidePullback.hom_ext selected[u, f]
        · intro j
          rw [Category.assoc, Category.assoc, choose_leg, modified_leg]
          exact dite_eq_right (Ne.symm (omitted j))
        · rw [Category.assoc, Category.assoc, choose_base, modified_base]
      have sameSource : modified = p := (cancel_mono choose).mp eq_path
      have sameLeg := congrArg (· ≫ leg i) sameSource
      rw [modified_leg] at sameLeg
      have at_i : value i = q.val := dite_eq_left rfl
      exact at_i.symm.trans sameLeg
    exact ⟨fun q q' ↦ Subtype.ext ((same q).trans (same q').symm)⟩
  · intro fibers
    change Mono choose
    constructor
    intro T p q equalPaths
    have same_base : p ≫ base = q ≫ base := by
      have h := congrArg (· ≫ targetBase) equalPaths
      simpa only [Category.assoc, choose_base] using h
    apply WidePullback.hom_ext f
    · intro i
      by_cases hi : ∃ j, u j = i
      · obtain ⟨j, rfl⟩ := hi
        have h := congrArg (· ≫ targetLeg j) equalPaths
        simpa only [Category.assoc, choose_leg] using h
      · let pLeg : {z : T ⟶ R i // z ≫ f i = p ≫ base} := ⟨p ≫ leg i, over_base p i⟩
        let qLeg : {z : T ⟶ R i // z ≫ f i = p ≫ base} :=
          ⟨q ≫ leg i, (over_base q i).trans same_base.symm⟩
        exact congrArg Subtype.val ((fibers T p i (fun j hj ↦ hi ⟨j, hj⟩)).allEq pLeg qLeg)
    · exact same_base

variable [CartesianMonoidalCategory C] [BraidedCategory C]
  {B : C} {R : I → C} [RingObj B] [∀ i, RingObj (R i)]
  (u : J → I) (f : ∀ i, R i ⟶ B) [∀ i, IsRingHom (f i)]

local notation "HasDisk[" A "]" => HasEqualizer (𝟙 A * 𝟙 A) (0 : A ⟶ A)
local notation "D[" A "]" => firstOrderInfinitesimals A

variable [HasDisk[B]] [∀ i, HasDisk[R i]]
  [HasWidePullback D[B] (fun i ↦ D[R i]) (fun i ↦ map (f i))]
  [HasWidePullback D[B] (fun j ↦ D[R (u j)]) (fun j ↦ map (f (u j)))]

/-- The native fixed-base selector on square-zero disks is monic exactly when each omitted
factor has at most one lift at every generalized stage over the base of an actual source
point at that stage. -/
theorem mono_diskWidePullbackSelect_iff :
    Mono selectMap[u, fun i ↦ map (f i)] ↔
      ∀ (T : C) (p : T ⟶ widePullback D[B] (fun i ↦ D[R i]) (fun i ↦ map (f i)))
        (i : I), (∀ j, u j ≠ i) →
          Subsingleton {q : T ⟶ D[R i] // q ≫ map (f i) =
            p ≫ WidePullback.base (fun k ↦ map (f k))} :=
  wideSelection_mono_iff u (fun i ↦ map (f i))

end CategoryTheory.firstOrderInfinitesimals
