/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.CategoryTheory.Types.Basic
import MathlibExt.AlgebraicTopology.ModelCategory.FunctorInjective.OriginalSliceContinuousHistory

/-!
# Detection of an earlier point at the actual next birth

The earlier AFTER point is observed along the original BEFORE cocone leg.
A map out of BEFORE detects it outside the overlap exactly when a Boolean
observer factoring through that map separates it from the overlap image.
-/

set_option autoImplicit false

universe w t uD vD

open CategoryTheory Limits
open CategoryTheory.SmallObject
open CategoryTheory.SmallObject.DiagramActionCapture
open CategoryTheory.SmallObject.DiagramSliceExhaustion
open CategoryTheory.SmallObject.OriginalTransfiniteSliceFiltration
  (Entry HistoryIndex after before birth birthSeed beforeCocone beforeComponentCocone
    earlierToBefore entryStep history history_eq lowerHistoryBeforeIso lowerHistoryBeforeIso_fac
    lowerHistoryData nextBirth)

namespace OriginalTypeBirthEarlierStageDetectionClient

variable {D : Type uD} [Category.{vD} D]
  {α : Type t} {cells : α → Arrow (Type)} {F G : D ⥤ Type} {f : F ⟶ G}
  {P : D → Type w} [∀ d, PartialOrder (P d)]
  (θ : PointwiseCellTreePresentation (s := cells) f P)
  (L : ∀ d, LowerSetColimitData (θ.component d).tree.diagram)
  (χ : Cardinal.{w}) [Fact χ.IsRegular] [LocallySmall.{w} (Type)]
  (hω : Cardinal.aleph0 < χ) (hArrow : HasCardinalLT (Arrow D) χ)
  (good : ∀ d, (θ.component d).tree.IsGood χ)

local notation "HBefore" => before θ L χ hω hArrow good
local notation "HAfter" => after θ L χ hω hArrow good
local notation "HBirth" => birth θ L χ hω hArrow good
local notation "HCocone" => beforeCocone θ L χ hω hArrow good
local notation "HComponent" => beforeComponentCocone θ L χ hω hArrow good
local notation "HEarlier" => earlierToBefore θ L χ hω hArrow good
local notation "HLower" => lowerHistoryData θ L χ hω hArrow good
local notation "HBeforeIso" => lowerHistoryBeforeIso θ L χ hω hArrow good

/-- The stored birth is the next birth on the same entry's BEFORE and seed. -/
private theorem birth_eq_nextBirth (stage : HistoryIndex (P := P)) :
    HBirth stage =
      nextBirth θ L χ hω hArrow good (HBefore stage) (birthSeed θ χ good stage) := by
  let motive (entry : Entry θ L χ good stage) : Prop :=
    entry.birth = nextBirth θ L χ hω hArrow good entry.before (birthSeed θ χ good stage)
  have step : motive (entryStep θ L χ hω hArrow good stage
      (fun past _ => history θ L χ hω hArrow good past)) := rfl
  exact (congrArg motive (history_eq θ L χ hω hArrow good stage)).mpr step

/-- Detection under a supplied `β` gives an observer and excludes an overlap preimage. -/
theorem earlier_stage_overlap_exclusion_of_detection
    (oldStage stage : HistoryIndex (P := P)) (hOld : oldStage < stage) (d : D)
    (oldPoint : (HAfter oldStage).toFunctor.obj d) (B : Type) :
    let previous : Set.Iio stage := ⟨oldStage, hOld⟩
    let U := HBefore stage
    let E := nextBirth θ L χ hω hArrow good U (birthSeed θ χ good stage)
    let oldLeg := (HEarlier oldStage stage hOld).toNatTrans
    let x := oldLeg.app d oldPoint
    let O := (OriginalSlice.ofBounded χ E.overlap).toFunctor.obj d
    let i := E.intoBefore.toNatTrans.app d
    ∀ (β : U.toFunctor.obj d ⟶ B),
      HBirth stage = E ∧
      ((HCocone stage).ι.app previous).right = oldLeg ∧
      ((HComponent stage d).ι.app previous).right = oldLeg.app d ∧
      ((HLower).ι (LowerSet.Iio stage) previous ≫ (HBeforeIso stage).hom) =
        (HCocone stage).ι.app previous ∧
      ((∀ y : O, β (i y) ≠ β x) ↔
        ∃ test : B ⟶ Bool, (β ≫ test) x = true ∧ ∀ y : O, (β ≫ test) (i y) = false) ∧
      ((∀ y : O, β (i y) ≠ β x) → ¬ ∃ y : O, i y = x) := by
  let U := HBefore stage
  let E := nextBirth θ L χ hω hArrow good U (birthSeed θ χ good stage)
  let oldLeg := (HEarlier oldStage stage hOld).toNatTrans
  let x := oldLeg.app d oldPoint
  let O := (OriginalSlice.ofBounded χ E.overlap).toFunctor.obj d
  let i := E.intoBefore.toNatTrans.app d
  refine fun β => ⟨birth_eq_nextBirth θ L χ hω hArrow good stage, rfl, rfl,
    lowerHistoryBeforeIso_fac θ L χ hω hArrow good stage ⟨oldStage, hOld⟩, ?_, ?_⟩
  · constructor
    · intro detect
      classical
      let test : B ⟶ Bool := TypeCat.ofHom (fun value => if value = β x then true else false)
      refine ⟨test, ?_, ?_⟩
      · change (if β x = β x then true else false) = true
        exact ite_eq_left rfl
      · intro y
        change (if β (i y) = β x then true else false) = false
        exact ite_eq_right (detect y)
    · rintro ⟨test, hit, miss⟩ y equality
      have observed : (β ≫ test) (i y) = (β ≫ test) x :=
        congrArg (fun value : B => test value) equality
      exact Bool.false_ne_true ((miss y).symm.trans (observed.trans hit))
  · intro detect
    rintro ⟨y, equality⟩
    exact detect y (congrArg (fun value : U.toFunctor.obj d => β value) equality)

end OriginalTypeBirthEarlierStageDetectionClient
