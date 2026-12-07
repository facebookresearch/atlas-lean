/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideSelFiberStage
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideSelectionFiber
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideSelectionFiber
import all
 MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackSelectionImage
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
Boolean negation interchanges the ordered omitted values `30` and `18` in `ZMod 36`.
The independent empty-selector lifts still read the base `2` in `ZMod 4`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped RingObj

namespace SquareZeroWideSelFiberStageTest

open SquareZeroWidePullbackSelectionImageTest (B F D T disk disk_coord baseTwo_coord red
  flatArrows flatWide flatPoint I J select positiveTarget selectFlat)
open SquareZeroWideSelectionFiberTest (omitted original originalFiber choices repeatCompatible
  emptySelect emptyTarget emptyChoices)
open CategoryTheory.firstOrderInfinitesimals.WideSelection
  (omittedValues repeatedAgree completeFactor completeFactor_base)

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev g : Bool ⟶ Bool := ↾Bool.not
private abbrev y : Bool ⟶ flatWide J := ↾fun _ ↦ positiveTarget PUnit.unit
private abbrev e {K : Type} (s : K → I) (p : Bool ⟶ flatWide K) :=
  diskWidePullbackSelectFiberEquiv s (fun _ : I ↦ red) p
private abbrev restrict {K : Type} (s : K → I) (p : Bool ⟶ flatWide K) :=
  diskWidePullbackSelectFiberPrecomp s (fun _ : I ↦ red) g p
private abbrev restrictData {K : Type} (s : K → I) (p : Bool ⟶ flatWide K) :=
  diskWidePullbackSelectDataPrecomp s (fun _ : I ↦ red) g p

private def sourceAt : Bool → {x : T ⟶ flatWide I // x ≫ selectFlat select = positiveTarget}
  | false => originalFiber 30 (by decide) (by decide)
  | true => originalFiber 18 (by decide) (by decide)

private def source : {x : Bool ⟶ flatWide I // x ≫ selectFlat select = y} := by
  refine ⟨↾fun b ↦ (sourceAt b).val PUnit.unit, ?_⟩
  exact ConcreteCategory.hom_ext _ _ (fun b ↦
    ConcreteCategory.congr_hom (sourceAt b).property PUnit.unit)

private def valueAt (b : Bool) : F := if b then 18 else 30

private theorem sourceProjection (b : Bool) :
    ι F ((source.val ≫ WidePullback.π (flatArrows I) 1) b) = valueAt b := by
  cases b
  · change ι F ((original 30 (by decide) (by decide) ≫
      WidePullback.π (flatArrows I) 1) PUnit.unit) = 30
    unfold original flatPoint
    rw [WidePullback.lift_π]
    exact disk_coord 30 (by decide)
  · change ι F ((original 18 (by decide) (by decide) ≫
      WidePullback.π (flatArrows I) 1) PUnit.unit) = 18
    unfold original flatPoint
    rw [WidePullback.lift_π]
    exact disk_coord 18 (by decide)

example (b : Bool) :
    ι F (((e select (g ≫ y) (restrict select y source)).val omitted).val b) = valueAt (!b) ∧
    ι F (((restrictData select y (e select y source)).val omitted).val b) = valueAt (!b) := by
  constructor
  · change ι F ((source.val ≫ WidePullback.π (flatArrows I) 1) (!b)) = valueAt (!b)
    exact sourceProjection (!b)
  · change ι F ((source.val ≫ WidePullback.π (flatArrows I) 1) (!b)) = valueAt (!b)
    exact sourceProjection (!b)

private def choiceAt (b : Bool) (a : {i : I // ¬ ∃ j, select j = i}) :=
  if b then choices 18 (by decide) (by decide) a else choices 30 (by decide) (by decide) a

private theorem stageRepeat (j k : J) (h : select j = select k) :
    cast (congrArg (fun _ : I ↦ Bool ⟶ D F) h) (y ≫ WidePullback.π (flatArrows J) j) =
      y ≫ WidePullback.π (flatArrows J) k := by
  rw [cast_eq]
  have p := repeatCompatible j k h
  rw [cast_eq] at p
  exact ConcreteCategory.hom_ext _ _ (fun _ ↦ ConcreteCategory.congr_hom p PUnit.unit)

private def data : {_rest : omittedValues select (flatArrows I) y //
    repeatedAgree select (flatArrows I) y} :=
  ⟨fun a ↦ ⟨↾fun b ↦ (choiceAt b a).val PUnit.unit, by
    exact ConcreteCategory.hom_ext _ _ (fun b ↦
      ConcreteCategory.congr_hom (choiceAt b a).property PUnit.unit)⟩, stageRepeat⟩

private theorem dataProjection (b : Bool) : ι F ((data.val omitted).val b) = valueAt b := by
  cases b
  · exact disk_coord 30 (by decide)
  · exact disk_coord 18 (by decide)

private theorem inverseProjection (p : Bool ⟶ flatWide J)
    (z : {_rest : omittedValues select (flatArrows I) p // repeatedAgree select (flatArrows I) p}) :
    ((e select p).symm z).val ≫ WidePullback.π (flatArrows I) 1 = (z.val omitted).val := by
  change WidePullback.lift (arrows := flatArrows I) (p ≫ WidePullback.base (flatArrows J))
    (completeFactor select (flatArrows I) p z.val)
    (completeFactor_base select (flatArrows I) p z.val) ≫ WidePullback.π (flatArrows I) 1 = _
  rw [WidePullback.lift_π, completeFactor, dite_eq_right omitted.property]

example (b : Bool) :
    ι F ((((e select (g ≫ y)).symm (restrictData select y data)).val ≫
      WidePullback.π (flatArrows I) 1) b) = valueAt (!b) ∧
    ι F (((restrict select y ((e select y).symm data)).val ≫
      WidePullback.π (flatArrows I) 1) b) = valueAt (!b) := by
  constructor
  · rw [inverseProjection]
    exact dataProjection (!b)
  · change ι F ((((e select y).symm data).val ≫ WidePullback.π (flatArrows I) 1) (!b)) = _
    rw [inverseProjection]
    exact dataProjection (!b)

private def zeroTarget : T ⟶ flatWide Empty :=
  WidePullback.lift (arrows := flatArrows Empty) (↾fun _ ↦ disk (0 : B) (by decide))
    (fun j ↦ j.elim) (fun j ↦ j.elim)

private def y₀ : Bool ⟶ flatWide Empty :=
  ↾fun b ↦ if b then zeroTarget PUnit.unit else emptyTarget PUnit.unit

private theorem zeroOver : (↾fun _ : T ↦ disk (0 : F) (by decide)) ≫ map red =
    zeroTarget ≫ WidePullback.base (flatArrows Empty) := by
  unfold zeroTarget
  rw [WidePullback.lift_base]
  apply ConcreteCategory.hom_ext
  intro x
  apply (mono_iff_injective (ι B)).mp inferInstance
  exact (ConcreteCategory.congr_hom (map_ι red) _).trans
    ((congrArg red (disk_coord (0 : F) (by decide))).trans
      ((by decide : red 0 = (0 : B)).trans (disk_coord (0 : B) (by decide)).symm))

private def data₀ : {_rest : omittedValues emptySelect (flatArrows I) y₀ //
    repeatedAgree emptySelect (flatArrows I) y₀} :=
  ⟨fun a ↦ ⟨↾fun b ↦ if b then disk (0 : F) (by decide) else (emptyChoices a).val PUnit.unit, by
    apply ConcreteCategory.hom_ext
    intro b
    cases b
    · exact ConcreteCategory.congr_hom (emptyChoices a).property PUnit.unit
    · exact ConcreteCategory.congr_hom zeroOver PUnit.unit⟩, fun j ↦ j.elim⟩

private theorem inverseBase (p : Bool ⟶ flatWide Empty)
    (z : {_rest : omittedValues emptySelect (flatArrows I) p //
      repeatedAgree emptySelect (flatArrows I) p}) :
    ((e emptySelect p).symm z).val ≫ WidePullback.base (flatArrows I) =
      p ≫ WidePullback.base (flatArrows Empty) := by
  change WidePullback.lift (arrows := flatArrows I) (p ≫ WidePullback.base (flatArrows Empty))
    (completeFactor emptySelect (flatArrows I) p z.val)
    (completeFactor_base emptySelect (flatArrows I) p z.val) ≫ WidePullback.base (flatArrows I) = _
  exact WidePullback.lift_base _ _ _ _

private theorem emptyBaseRead : ι B ((emptyTarget ≫ WidePullback.base (flatArrows Empty))
    PUnit.unit) = 2 := by
  unfold emptyTarget flatPoint
  rw [WidePullback.lift_base]
  exact baseTwo_coord

example : ι B ((y₀ ≫ WidePullback.base (flatArrows Empty)) true) = 0 := by
  change ι B ((zeroTarget ≫ WidePullback.base (flatArrows Empty)) PUnit.unit) = 0
  unfold zeroTarget
  rw [WidePullback.lift_base]
  exact disk_coord (0 : B) (by decide)

example :
    ι B ((((e emptySelect (g ≫ y₀)).symm (restrictData emptySelect y₀ data₀)).val ≫
      WidePullback.base (flatArrows I)) true) = 2 ∧
    ι B (((restrict emptySelect y₀ ((e emptySelect y₀).symm data₀)).val ≫
      WidePullback.base (flatArrows I)) true) = 2 := by
  constructor
  · rw [inverseBase]
    exact emptyBaseRead
  · change ι B ((((e emptySelect y₀).symm data₀).val ≫ WidePullback.base (flatArrows I)) false) = _
    rw [inverseBase]
    exact emptyBaseRead

end SquareZeroWideSelFiberStageTest
