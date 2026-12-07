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
# Fibers of wide pullback selection on square-zero disks

At a prescribed target point the selected data are fixed. One may choose a disk lift
of the target base in every omitted factor, provided repeated selections agree.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v i j

namespace WideSelection

variable {C : Type u} [Category.{v} C] {I : Type i} {J : Type j} {B T : C} {X : I → C}
  (sel : J → I) (f : ∀ i, X i ⟶ B)

local notation "selected[" s "," fs "]" => (fun j ↦ fs (s j))

variable [HasWidePullback B X f] [HasWidePullback B (fun j ↦ X (sel j)) selected[sel,f]]

local notation "W" => widePullback B X f
local notation "V" => widePullback B (fun j ↦ X (sel j)) selected[sel,f]
local notation "select" =>
  WidePullback.lift (arrows := selected[sel,f]) (WidePullback.base f)
    (fun j ↦ WidePullback.π f (sel j)) (fun j ↦ WidePullback.π_arrow f (sel j))

private abbrev omittedValues (point : T ⟶ V) := ∀ a : {i : I // ¬ ∃ j, sel j = i},
  {z : T ⟶ X a.val // z ≫ f a.val = point ≫ WidePullback.base selected[sel,f]}
private abbrev repeatedAgree (point : T ⟶ V) := ∀ j k (h : sel j = sel k),
  cast (congrArg (fun i ↦ T ⟶ X i) h) (point ≫ WidePullback.π selected[sel,f] j) =
    point ≫ WidePullback.π selected[sel,f] k

private def completeFactor (point : T ⟶ V) (rest : omittedValues sel f point)
    (a : I) : T ⟶ X a :=
  @dite (T ⟶ X a) (∃ j, sel j = a) (Classical.propDecidable _) (fun h ↦
    cast (congrArg (fun i ↦ T ⟶ X i) h.choose_spec)
      (point ≫ WidePullback.π selected[sel,f] h.choose)) (fun h ↦ (rest ⟨a, h⟩).val)

omit [HasWidePullback B X f] in
private theorem completeFactor_base (point : T ⟶ V) (rest : omittedValues sel f point) (a : I) :
    completeFactor sel f point rest a ≫ f a = point ≫ WidePullback.base selected[sel,f] := by
  classical
  by_cases h : ∃ j, sel j = a
  · rw [completeFactor, dite_eq_left h]
    have read (j : J) (e : sel j = a) :
        cast (congrArg (fun i ↦ T ⟶ X i) e) (point ≫ WidePullback.π selected[sel,f] j) ≫ f a =
          point ≫ WidePullback.base selected[sel,f] := by
      cases e
      rw [cast_eq, Category.assoc, WidePullback.π_arrow]
    exact read h.choose h.choose_spec
  · rw [completeFactor, dite_eq_right h]
    exact (rest ⟨a, h⟩).property

omit [HasWidePullback B X f] in
private theorem completeFactor_selected (point : T ⟶ V) (rest : omittedValues sel f point)
    (h : repeatedAgree sel f point) (j : J) :
    completeFactor sel f point rest (sel j) = point ≫ WidePullback.π selected[sel,f] j := by
  classical
  have occurs : ∃ k, sel k = sel j := ⟨j, rfl⟩
  rw [completeFactor, dite_eq_left occurs]
  exact h occurs.choose j occurs.choose_spec

private theorem sourceLeg_transport (x : T ⟶ W) {a a' : I} (e : a = a') :
    cast (congrArg (fun i ↦ T ⟶ X i) e) (x ≫ WidePullback.π f a) =
      x ≫ WidePullback.π f a' := by
  cases e
  rfl

local notation "Fiber[" p "]" => {x : T ⟶ W // x ≫ select = p}
local notation "Data[" p "]" => {_rest : omittedValues sel f p // repeatedAgree sel f p}

private theorem selectedRead (point : T ⟶ V) (z : Fiber[point]) (j : J) :
    point ≫ WidePullback.π selected[sel,f] j = z.val ≫ WidePullback.π f (sel j) := by
  have hj : select ≫ WidePullback.π selected[sel,f] j = WidePullback.π f (sel j) :=
    WidePullback.lift_π _ _ _ _ j
  have h := congrArg (fun a : T ⟶ V ↦ a ≫ WidePullback.π selected[sel,f] j) z.property
  rw [Category.assoc, hj] at h
  exact h.symm

private theorem baseRead (point : T ⟶ V) (z : Fiber[point]) :
    point ≫ WidePullback.base selected[sel,f] = z.val ≫ WidePullback.base f := by
  have hb : select ≫ WidePullback.base selected[sel,f] = WidePullback.base f :=
    WidePullback.lift_base _ _ _ _
  have h := congrArg (fun a : T ⟶ V ↦ a ≫ WidePullback.base selected[sel,f]) z.property
  rw [Category.assoc, hb] at h
  exact h.symm

private def readFiber (point : T ⟶ V) (z : Fiber[point]) : Data[point] :=
  ⟨fun a ↦ ⟨z.val ≫ WidePullback.π f a.val, by
    rw [Category.assoc, WidePullback.π_arrow, baseRead sel f point z]⟩, by
    intro j k h
    rw [selectedRead sel f point z j, selectedRead sel f point z k]
    exact sourceLeg_transport f z.val h⟩

private def rebuildFiber (point : T ⟶ V) (z : Data[point]) : Fiber[point] := by
  let result := WidePullback.lift (arrows := f) (point ≫ WidePullback.base selected[sel,f])
    (completeFactor sel f point z.val) (completeFactor_base sel f point z.val)
  refine ⟨result, ?_⟩
  apply WidePullback.hom_ext selected[sel,f]
  · intro j
    have hj : select ≫ WidePullback.π selected[sel,f] j = WidePullback.π f (sel j) :=
      WidePullback.lift_π _ _ _ _ j
    rw [Category.assoc, hj]
    exact (WidePullback.lift_π _ _ _ _ _).trans
      (completeFactor_selected sel f point z.val z.property j)
  · have hb : select ≫ WidePullback.base selected[sel,f] = WidePullback.base f :=
      WidePullback.lift_base _ _ _ _
    rw [Category.assoc, hb]
    exact WidePullback.lift_base _ _ _ _

omit [HasWidePullback B X f] in
private theorem completeFactor_omitted (point : T ⟶ V) (rest : omittedValues sel f point)
    (a : {i : I // ¬ ∃ j, sel j = i}) : completeFactor sel f point rest a = (rest a).val := by
  classical
  unfold completeFactor
  rw [dite_eq_right a.property]

private def selectionFiberEquiv (point : T ⟶ V) :
    {z : T ⟶ W // z ≫ select = point} ≃
      {_rest : omittedValues sel f point // repeatedAgree sel f point} where
  toFun := readFiber sel f point
  invFun := rebuildFiber sel f point
  left_inv z := by
    apply Subtype.ext
    apply WidePullback.hom_ext f
    · intro a
      change WidePullback.lift (arrows := f) _ _ _ ≫ WidePullback.π f a = _
      refine (WidePullback.lift_π _ _ _ _ a).trans ?_
      by_cases h : ∃ j, sel j = a
      · obtain ⟨j, rfl⟩ := h
        rw [completeFactor_selected sel f point _ (readFiber sel f point z).property]
        exact selectedRead sel f point z j
      · exact completeFactor_omitted sel f point _ ⟨a, h⟩
    · change WidePullback.lift (arrows := f) _ _ _ ≫ WidePullback.base f = _
      exact (WidePullback.lift_base _ _ _ _).trans (baseRead sel f point z)
  right_inv z := by
    apply Subtype.ext
    funext a
    apply Subtype.ext
    change WidePullback.lift (arrows := f) _ _ _ ≫ WidePullback.π f a.val = _
    exact (WidePullback.lift_π _ _ _ _ a.val).trans (completeFactor_omitted sel f point _ a)

end WideSelection

section Disks

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type i} {J : Type j} {B : C} {R : I → C} {T : C}
  (sel : J → I) (f : ∀ i, R i ⟶ B)
  [RingObj B] [∀ i, RingObj (R i)] [∀ i, IsRingHom (f i)]

local notation "HasDisk[" X "]" => HasEqualizer (𝟙 X * 𝟙 X) (0 : X ⟶ X)
local notation "D[" X "]" => firstOrderInfinitesimals X
local notation "arrows[" fs "]" => (fun i ↦ map (fs i))
local notation "selected[" s "," fs "]" => (fun j ↦ map (fs (s j)))

variable [HasDisk[B]] [∀ i, HasDisk[R i]]
  [HasWidePullback D[B] (fun i ↦ D[R i]) arrows[f]]
  [HasWidePullback D[B] (fun j ↦ D[R (sel j)]) selected[sel,f]]

local notation "Src" => widePullback D[B] (fun i ↦ D[R i]) arrows[f]
local notation "Tgt" => widePullback D[B] (fun j ↦ D[R (sel j)]) selected[sel,f]
local notation "select" =>
  WidePullback.lift (arrows := selected[sel,f]) (WidePullback.base arrows[f])
    (fun j ↦ WidePullback.π arrows[f] (sel j)) (fun j ↦ WidePullback.π_arrow arrows[f] (sel j))

/-- At any stage `T`, the fiber of the native wide disk selector over `y` is equivalent to the
family of choices in the omitted disk fibers over the base of `y`, subject to agreement of
repeated selected coordinates after transport. The forward map reads omitted projections; its
inverse forms the original wide lift from the prescribed base, selected coordinates, and
omitted choices. In particular a repeated disagreement gives an empty fiber, and an empty
selection still prescribes the base. -/
def diskWidePullbackSelectFiberEquiv (y : T ⟶ Tgt) :
    {x : T ⟶ Src // x ≫ select = y} ≃
      {_rest : (∀ a : {i : I // ¬ ∃ j, sel j = i},
        {z : T ⟶ D[R a.val] // z ≫ map (f a.val) = y ≫ WidePullback.base selected[sel,f]}) //
        ∀ j k (h : sel j = sel k),
          cast (congrArg (fun i ↦ T ⟶ D[R i]) h) (y ≫ WidePullback.π selected[sel,f] j) =
            y ≫ WidePullback.π selected[sel,f] k} :=
  WideSelection.selectionFiberEquiv sel arrows[f] y

end Disks

end CategoryTheory.firstOrderInfinitesimals
