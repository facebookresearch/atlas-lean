/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideSelectionFiber
import all
 MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackSelectionImage
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Tactic.FinCases

/-!
For selection `(2,0,2,0)` over `2` in `ZMod 4`, the omitted factor admits both `18` and `30`
in `ZMod 36`. The inconsistent target `(30,6,18,6)` has the same base but no preimage.
The empty target still prescribes the nonzero base `2`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped RingObj

namespace SquareZeroWideSelectionFiberTest

open CategoryTheory.firstOrderInfinitesimals.WideSelection (completeFactor completeFactor_base)

open SquareZeroWidePullbackSelectionImageTest (B F D T reduction disk disk_coord baseTwo
  baseTwo_coord red overTwo flatArrows flatWide flatPoint I J select value positiveTarget
  targetValue targetValue_sq selectFlat)

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev omitted : {i : I // ¬ ∃ j, select j = i} :=
  ⟨1, by rintro ⟨j, h⟩; fin_cases j <;> revert h <;> decide⟩

private abbrev fiberEquiv :=
  diskWidePullbackSelectFiberEquiv select (fun _ : I ↦ red) positiveTarget

private def srcValue (a : F) (i : I) : F := if i = 1 then a else value i
private theorem srcSq (a : F) (ha : a * a = 0) (i : I) : srcValue a i * srcValue a i = 0 := by
  fin_cases i
  · change value (0 : I) * value 0 = 0
    decide
  · exact ha
  · change value (2 : I) * value 2 = 0
    decide
private theorem srcOver (a : F) (ha : reduction a = 2) (i : I) :
    reduction (srcValue a i) = 2 := by
  fin_cases i
  · change reduction (value (0 : I)) = 2
    decide
  · exact ha
  · change reduction (value (2 : I)) = 2
    decide

private def original (a : F) (hs : a * a = 0) (hr : reduction a = 2) : T ⟶ flatWide I :=
  flatPoint (fun i ↦ disk (srcValue a i) (srcSq a hs i))
    (fun i ↦ overTwo _ _ (srcOver a hr i))

private theorem positiveLeg (j : J) : positiveTarget ≫ WidePullback.π (flatArrows J) j =
    (↾fun _ ↦ disk (targetValue j) (targetValue_sq j)) := WidePullback.lift_π _ _ _ _ j
private theorem positiveBase : positiveTarget ≫ WidePullback.base (flatArrows J) =
    (↾fun _ ↦ baseTwo) := WidePullback.lift_base _ _ _ _

private def originalFiber (a : F) (hs : a * a = 0) (hr : reduction a = 2) :
    {x : T ⟶ flatWide I // x ≫ selectFlat select = positiveTarget} := by
  refine ⟨original a hs hr, ?_⟩
  apply WidePullback.hom_ext (flatArrows J)
  · intro j
    have hp : selectFlat select ≫ WidePullback.π (flatArrows J) j =
        WidePullback.π (flatArrows I) (select j) := WidePullback.lift_π _ _ _ _ j
    have ho : original a hs hr ≫ WidePullback.π (flatArrows I) (select j) =
        (↾fun _ ↦ disk (srcValue a (select j)) (srcSq a hs (select j))) :=
      WidePullback.lift_π _ _ _ _ _
    rw [Category.assoc, hp, ho, positiveLeg]
    fin_cases j <;> rfl
  · have hb : selectFlat select ≫ WidePullback.base (flatArrows J) =
        WidePullback.base (flatArrows I) := WidePullback.lift_base _ _ _ _
    have ho : original a hs hr ≫ WidePullback.base (flatArrows I) = (↾fun _ ↦ baseTwo) :=
      WidePullback.lift_base _ _ _ _
    rw [Category.assoc, hb, ho, positiveBase]

private theorem forwardRead (a : F) (hs : a * a = 0) (hr : reduction a = 2) :
    ι F (((fiberEquiv (originalFiber a hs hr)).val omitted).val PUnit.unit) = a := by
  change ι F ((original a hs hr ≫ WidePullback.π (flatArrows I) 1) PUnit.unit) = a
  unfold original flatPoint
  rw [WidePullback.lift_π]
  exact disk_coord a hs

example : ι F (((fiberEquiv (originalFiber 18 (by decide) (by decide))).val omitted).val
      PUnit.unit) = 18 ∧
    ι F (((fiberEquiv (originalFiber 30 (by decide) (by decide))).val omitted).val
      PUnit.unit) = 30 := ⟨forwardRead 18 _ _, forwardRead 30 _ _⟩

private theorem repeatCompatible (j k : J) (h : select j = select k) :
    cast (congrArg (fun _ : I ↦ T ⟶ D F) h)
      (positiveTarget ≫ WidePullback.π (flatArrows J) j) =
      positiveTarget ≫ WidePullback.π (flatArrows J) k := by
  rw [cast_eq, positiveLeg, positiveLeg]
  fin_cases j <;> fin_cases k <;> first | rfl | (exfalso; revert h; decide)

private def choices (a : F) (hs : a * a = 0) (hr : reduction a = 2) :
    ∀ _ : {i : I // ¬ ∃ j, select j = i},
      {x : T ⟶ D F // x ≫ map red = positiveTarget ≫ WidePullback.base (flatArrows J)} :=
  fun _ ↦ ⟨↾fun _ ↦ disk a hs, by
    rw [positiveBase]
    exact ConcreteCategory.hom_ext _ _ (fun _ ↦ overTwo a hs hr)⟩

private theorem inverseRead (a : F) (hs : a * a = 0) (hr : reduction a = 2) :
    ι F (((fiberEquiv.symm ⟨choices a hs hr, repeatCompatible⟩).val ≫
      WidePullback.π (flatArrows I) 1) PUnit.unit) = a := by
  classical
  let rest := choices a hs hr
  change ι F ((WidePullback.lift (arrows := flatArrows I)
    (positiveTarget ≫ WidePullback.base (flatArrows J))
    (completeFactor select (flatArrows I) positiveTarget rest)
    (completeFactor_base select (flatArrows I) positiveTarget rest) ≫
      WidePullback.π (flatArrows I) 1) PUnit.unit) = a
  rw [WidePullback.lift_π, completeFactor, dite_eq_right omitted.property]
  exact disk_coord a hs

example : ι F (((fiberEquiv.symm ⟨choices 18 (by decide) (by decide), repeatCompatible⟩).val ≫
      WidePullback.π (flatArrows I) 1) PUnit.unit) = 18 ∧
    ι F (((fiberEquiv.symm ⟨choices 30 (by decide) (by decide), repeatCompatible⟩).val ≫
      WidePullback.π (flatArrows I) 1) PUnit.unit) = 30 :=
  ⟨inverseRead 18 _ _, inverseRead 30 _ _⟩

private def wrongValue (j : J) : F := ![30, 6, 18, 6] j
private theorem wrongSq (j : J) : wrongValue j * wrongValue j = 0 := by
  fin_cases j <;> decide
private theorem wrongOver (j : J) : reduction (wrongValue j) = 2 := by
  fin_cases j <;> decide
private def wrongTarget : T ⟶ flatWide J :=
  flatPoint (fun j ↦ disk (wrongValue j) (wrongSq j)) (fun j ↦ overTwo _ _ (wrongOver j))

example : IsEmpty {x : T ⟶ flatWide I // x ≫ selectFlat select = wrongTarget} := by
  refine ⟨fun x ↦ ?_⟩
  have readWrong (j : J) :
      ι F ((x.val ≫ WidePullback.π (flatArrows I) (select j)) PUnit.unit) = wrongValue j := by
    have hp : selectFlat select ≫ WidePullback.π (flatArrows J) j =
        WidePullback.π (flatArrows I) (select j) := WidePullback.lift_π _ _ _ _ j
    rw [← hp, ← Category.assoc, x.property, wrongTarget, flatPoint, WidePullback.lift_π]
    exact disk_coord _ (wrongSq j)
  have h := (readWrong (0 : J)).symm.trans (readWrong (2 : J))
  exact (by decide : (30 : F) ≠ 18) h

private abbrev emptySelect (j : Empty) : I := j.elim
private def emptyTarget : T ⟶ flatWide Empty := flatPoint (fun j ↦ j.elim) (fun j ↦ j.elim)
private abbrev emptyEquiv :=
  diskWidePullbackSelectFiberEquiv emptySelect (fun _ : I ↦ red) emptyTarget

private def emptyChoices : ∀ _ : {i : I // ¬ ∃ j, emptySelect j = i},
    {x : T ⟶ D F // x ≫ map red = emptyTarget ≫ WidePullback.base (flatArrows Empty)} :=
  fun _ ↦ ⟨↾fun _ ↦ disk (18 : F) (by decide), by
    rw [emptyTarget, flatPoint, WidePullback.lift_base]
    exact ConcreteCategory.hom_ext _ _ (fun _ ↦ overTwo 18 (by decide) (by decide))⟩

example : ι B (((emptyEquiv.symm ⟨emptyChoices, fun j ↦ j.elim⟩).val ≫ selectFlat emptySelect ≫
    WidePullback.base (flatArrows Empty)) PUnit.unit) = 2 := by
  have hp : selectFlat emptySelect ≫ WidePullback.base (flatArrows Empty) =
      WidePullback.base (flatArrows I) := WidePullback.lift_base _ _ _ _
  rw [hp]
  change ι B ((WidePullback.lift (arrows := flatArrows I)
    (emptyTarget ≫ WidePullback.base (flatArrows Empty))
    (completeFactor emptySelect (flatArrows I) emptyTarget emptyChoices)
    (completeFactor_base emptySelect (flatArrows I) emptyTarget emptyChoices) ≫
      WidePullback.base (flatArrows I)) PUnit.unit) = 2
  rw [WidePullback.lift_base, emptyTarget, flatPoint, WidePullback.lift_base]
  exact baseTwo_coord

end SquareZeroWideSelectionFiberTest
