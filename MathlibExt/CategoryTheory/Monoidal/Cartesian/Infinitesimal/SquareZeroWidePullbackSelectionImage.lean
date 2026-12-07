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
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Image of fixed-base wide pullback selection on disks

Repeated labels must prescribe the same disk point, after transport in the dependent
family. Each omitted factor must have a disk point over the prescribed base point.
In particular the condition over the base persists when the target family is empty.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped AddMonObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe v i j

variable {I : Type i} {J : Type j} {B : Type v} {R : I → Type v}
  (sel : J → I) (f : ∀ i, R i ⟶ B)
  [RingObj B] [∀ i, RingObj (R i)] [∀ i, IsRingHom (f i)]

local notation "HasDisk[" X "]" => HasEqualizer (𝟙 X * 𝟙 X) (0 : X ⟶ X)
local notation "D[" X "]" => firstOrderInfinitesimals X
local notation "diskArrows[" fs "]" => (fun index ↦ map (fs index))

variable [HasDisk[B]] [∀ i, HasDisk[R i]]
  [HasWidePullback D[B] (fun i ↦ D[R i]) diskArrows[f]]
  [HasWidePullback D[B] (fun j ↦ D[R (sel j)]) diskArrows[fun j ↦ f (sel j)]]

local notation "selected[" u "," fs "]" => (fun index ↦ map (fs (u index)))
local notation "selectMap[" u "," fs "]" =>
  WidePullback.lift (arrows := selected[u, fs]) (WidePullback.base diskArrows[fs])
    (fun index ↦ WidePullback.π diskArrows[fs] (u index))
    (fun index ↦ WidePullback.π_arrow diskArrows[fs] (u index))

/-- The actual fixed-base wide pullback selection has a preimage exactly when repeated
selected coordinates agree after transport and every omitted factor has a disk lift of
the given base point. -/
theorem mem_range_diskWidePullbackSelect_iff
    (y : widePullback D[B] (fun j ↦ D[R (sel j)]) selected[sel,f]) :
    y ∈ Set.range (selectMap[sel, f]) ↔
      (∀ j k (h : sel j = sel k),
        cast (congrArg (fun i ↦ D[R i]) h) (WidePullback.π selected[sel,f] j y) =
          WidePullback.π selected[sel,f] k y) ∧
      (∀ i, (¬ ∃ j, sel j = i) → ∃ x : D[R i],
        map (f i) x = WidePullback.base selected[sel,f] y) := by
  classical
  have proj (x : widePullback D[B] (fun i ↦ D[R i]) diskArrows[f]) (j : J) :
      WidePullback.π selected[sel,f] j (selectMap[sel, f] x) =
        WidePullback.π diskArrows[f] (sel j) x := by
    have h : selectMap[sel, f] ≫ WidePullback.π selected[sel,f] j =
        WidePullback.π diskArrows[f] (sel j) := WidePullback.lift_π _ _ _ _ j
    exact ConcreteCategory.congr_hom h x
  have base (x : widePullback D[B] (fun i ↦ D[R i]) diskArrows[f]) :
      WidePullback.base selected[sel,f] (selectMap[sel, f] x) =
        WidePullback.base diskArrows[f] x := by
    have h : selectMap[sel, f] ≫ WidePullback.base selected[sel,f] =
        WidePullback.base diskArrows[f] := WidePullback.lift_base _ _ _ _
    exact ConcreteCategory.congr_hom h x
  constructor
  · rintro ⟨x, rfl⟩
    constructor
    · intro j k h
      rw [proj, proj]
      have transported (i i' : I) (e : i = i') :
          cast (congrArg (fun a ↦ D[R a]) e) (WidePullback.π diskArrows[f] i x) =
            WidePullback.π diskArrows[f] i' x := by
        cases e
        rfl
      exact transported _ _ h
    · intro i _
      refine ⟨WidePullback.π diskArrows[f] i x, ?_⟩
      exact (ConcreteCategory.congr_hom (WidePullback.π_arrow diskArrows[f] i) x).trans
        (base x).symm
  · rintro ⟨hrepeat, homit⟩
    let coordinate (i : I) : D[R i] :=
      if hi : ∃ j, sel j = i then
        cast (congrArg (fun i ↦ D[R i]) hi.choose_spec)
          (WidePullback.π selected[sel,f] hi.choose y)
      else (homit i hi).choose
    have overBase (i : I) : map (f i) (coordinate i) = WidePullback.base selected[sel,f] y := by
      by_cases hi : ∃ j, sel j = i
      · dsimp only [coordinate]
        rw [dite_eq_left hi]
        have hj (j : J) (eq : sel j = i) :
            map (f i) (cast (congrArg (fun i ↦ D[R i]) eq) (WidePullback.π selected[sel,f] j y)) =
              WidePullback.base selected[sel,f] y := by
          cases eq
          exact ConcreteCategory.congr_hom (WidePullback.π_arrow selected[sel,f] j) y
        exact hj hi.choose hi.choose_spec
      · dsimp only [coordinate]
        rw [dite_eq_right hi]
        exact (homit i hi).choose_spec
    have chosen (j : J) : coordinate (sel j) = WidePullback.π selected[sel,f] j y := by
      have hi : ∃ k, sel k = sel j := ⟨j, rfl⟩
      dsimp only [coordinate]
      rw [dite_eq_left hi]
      exact hrepeat hi.choose j hi.choose_spec
    let basePoint : PUnit.{v + 1} ⟶ D[B] := ↾fun _ ↦ WidePullback.base selected[sel,f] y
    let factorPoint (i : I) : PUnit.{v + 1} ⟶ D[R i] := ↾fun _ ↦ coordinate i
    have compatible (i : I) : factorPoint i ≫ map (f i) = basePoint :=
      ConcreteCategory.hom_ext _ _ (fun _ ↦ overBase i)
    let sourcePoint := WidePullback.lift (arrows := diskArrows[f]) basePoint factorPoint compatible
    let x := sourcePoint PUnit.unit
    have sourceFactor (i : I) : sourcePoint ≫ WidePullback.π diskArrows[f] i = factorPoint i :=
      WidePullback.lift_π diskArrows[f] basePoint factorPoint compatible i
    have sourceBase : sourcePoint ≫ WidePullback.base diskArrows[f] = basePoint :=
      WidePullback.lift_base diskArrows[f] basePoint factorPoint compatible
    refine ⟨x, ?_⟩
    have e : (↾fun _ : PUnit.{v + 1} ↦ selectMap[sel, f] x) = (↾fun _ ↦ y) := by
      apply WidePullback.hom_ext selected[sel,f]
      · intro j
        apply ConcreteCategory.hom_ext
        intro t
        exact (proj x j).trans
          ((ConcreteCategory.congr_hom (sourceFactor (sel j)) PUnit.unit).trans (chosen j))
      · apply ConcreteCategory.hom_ext
        intro t
        exact (base x).trans (ConcreteCategory.congr_hom sourceBase PUnit.unit)
    exact ConcreteCategory.congr_hom e PUnit.unit

end CategoryTheory.firstOrderInfinitesimals
