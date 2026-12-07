/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWideSparseCoverStage
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWideSparseCoverFiber
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWideSparseCoverFiber
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorFamily

/-!
The stages `false` and `true` use different base tuples and different omitted tuples.
A map from three points selects `true`, `false`, `true`, keeping the sparse block
family with a shared label at a nonedge and one omitted label.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleWideSparseCoverStageTests

open HigherTupleWidePullbackFactorFamilyTests HigherTupleWidePullbackSparseExtensionFiberTests
attribute [local instance] PointwiseRingTest.typeCommRingObj

private def boolPair {X : Type} (lo hi : T ⟶ X) : Bool ⟶ X :=
  ↾fun b ↦ if b then hi PUnit.unit else lo PUnit.unit

private abbrev baseBool := boolPair commonPoint basePoint
private abbrev legsBool (i : Fin 3) := boolPair (patchFactor i) (factorPoint false 1)

private theorem legsOver (i : Fin 3) : legsBool i ≫ map 2 2 ringArrow = baseBool := by
  apply ConcreteCategory.hom_ext
  intro b
  cases b
  · exact ConcreteCategory.congr_hom (sameBase i) PUnit.unit
  · exact ConcreteCategory.congr_hom (point_over false 1) PUnit.unit

private def blockBool (a : Fin 3) : Bool ⟶ (blockCone a).pt :=
  WidePullbackCone.IsLimit.lift (blockLimit a) baseBool (fun i ↦ legsBool i.val)
    (fun i ↦ legsOver i.val)

private theorem blockBase (a : Fin 3) : blockBool a ≫ (blockCone a).base = baseBool :=
  WidePullbackCone.IsLimit.lift_base (blockLimit a) _ _ _

private theorem blockFactor (a : Fin 3) (i : family a) :
    blockBool a ≫ (blockCone a).π i = legsBool i.val :=
  WidePullbackCone.IsLimit.lift_π (blockLimit a) _ _ _ i

private theorem blockAgree (a b : Fin 3) (e : step a b) :
    blockBool a ≫ edgeLeftOnly a b e = blockBool b ≫ edgeRightOnly a b e := by
  apply WidePullbackCone.IsLimit.hom_ext (edgeLim a b e)
  · simp only [edgeLeftOnly, edgeRightOnly, Category.assoc, widePullbackTupleFactorMap_base]
    exact (blockBase a).trans (blockBase b).symm
  · intro i
    simp only [edgeLeftOnly, edgeRightOnly, Category.assoc, widePullbackTupleFactorMap_π]
    exact (blockFactor a ⟨i.val, i.property.1⟩).trans (blockFactor b ⟨i.val, i.property.2⟩).symm

private def stage : Fin 3 ⟶ Bool := ↾fun i ↦ decide (i ≠ 1)

private theorem movedBase (a : Fin 3) :
    (stage ≫ blockBool a) ≫ (blockCone a).base = stage ≫ baseBool := by
  rw [Category.assoc, blockBase]

private theorem movedAgree (a b : Fin 3) (e : step a b) :
    (stage ≫ blockBool a) ≫ edgeLeftOnly a b e = (stage ≫ blockBool b) ≫ edgeRightOnly a b e := by
  rw [Category.assoc, Category.assoc, blockAgree]

private abbrev here := widePullbackTupleSparseExtensionFiberEquiv
  (ringArrows (Fin 3)) 2 2 family blockCone baseBool blockBool blockBase full fullLimit
  step edgeConeOnly edgeLim familyConnected blockAgree blockLimit
private abbrev there := widePullbackTupleSparseExtensionFiberEquiv
  (ringArrows (Fin 3)) 2 2 family blockCone (stage ≫ baseBool) (fun a ↦ stage ≫ blockBool a)
  movedBase full fullLimit step edgeConeOnly edgeLim familyConnected movedAgree blockLimit

private def ambient : Bool ⟶ full.pt :=
  WidePullbackCone.IsLimit.lift fullLimit baseBool legsBool legsOver

private def sourcePoint : {z : Bool ⟶ full.pt //
    z ≫ full.base = baseBool ∧ ∀ a, z ≫ restriction a = blockBool a} := by
  refine ⟨ambient, WidePullbackCone.IsLimit.lift_base fullLimit _ _ _, fun a ↦ ?_⟩
  apply WidePullbackCone.IsLimit.hom_ext (blockLimit a)
  · rw [Category.assoc, widePullbackTupleFactorMap_base, blockBase]
    exact WidePullbackCone.IsLimit.lift_base fullLimit _ _ _
  · intro i
    rw [Category.assoc, widePullbackTupleFactorMap_π]
    exact (WidePullbackCone.IsLimit.lift_π fullLimit _ _ _ i.val).trans (blockFactor a i).symm

private def movedPoint : {z : Fin 3 ⟶ full.pt //
    z ≫ full.base = stage ≫ baseBool ∧ ∀ a, z ≫ restriction a = stage ≫ blockBool a} :=
  ⟨stage ≫ sourcePoint.val, by rw [Category.assoc, sourcePoint.property.1],
    fun a ↦ by rw [Category.assoc, sourcePoint.property.2 a]⟩

private abbrev sourceChoices (i : omitted) :
    {z : Bool ⟶ D Factor // z ≫ map 2 2 ringArrow = baseBool} :=
  ⟨legsBool i.val, legsOver i.val⟩
private abbrev movedChoices (i : omitted) :
    {z : Fin 3 ⟶ D Factor // z ≫ map 2 2 ringArrow = stage ≫ baseBool} :=
  ⟨stage ≫ (sourceChoices i).val, by rw [Category.assoc, (sourceChoices i).property]⟩

private abbrev readThenMove := stage ≫ ((here sourcePoint) missing).val
private abbrev moveThenRead := ((there movedPoint) missing).val
private abbrev liftThenMove := stage ≫ (here.symm sourceChoices).val
private abbrev moveThenLift := (there.symm movedChoices).val

private theorem readThenMove_leg : readThenMove = stage ≫ legsBool 2 := by
  change stage ≫ (ambient ≫ full.π 2) = _
  rw [ambient, WidePullbackCone.IsLimit.lift_π]

private theorem moveThenRead_leg : moveThenRead = stage ≫ legsBool 2 := by
  change (stage ≫ ambient) ≫ full.π 2 = _
  rw [Category.assoc, ambient, WidePullbackCone.IsLimit.lift_π]

private theorem liftThenMove_leg (i : Fin 3) : liftThenMove ≫ full.π i = stage ≫ legsBool i := by
  change (stage ≫ sparseExtensionLift (ringArrows (Fin 3)) 2 2 family blockCone
    baseBool blockBool blockBase full fullLimit sourceChoices) ≫ full.π i = _
  rw [Category.assoc, sparseExtensionLift, WidePullbackCone.IsLimit.lift_π, sparseExtensionLeg]
  split
  · rw [blockFactor]
  · rfl

private theorem moveThenLift_leg (i : Fin 3) : moveThenLift ≫ full.π i = stage ≫ legsBool i := by
  change sparseExtensionLift (ringArrows (Fin 3)) 2 2 family blockCone
    (stage ≫ baseBool) (fun a ↦ stage ≫ blockBool a) movedBase full fullLimit movedChoices ≫
      full.π i = _
  rw [sparseExtensionLift, WidePullbackCone.IsLimit.lift_π, sparseExtensionLeg]
  split
  · rw [Category.assoc, blockFactor]
  · rfl

private theorem liftThenMove_base : liftThenMove ≫ full.base = stage ≫ baseBool := by
  change (stage ≫ sparseExtensionLift (ringArrows (Fin 3)) 2 2 family blockCone
    baseBool blockBool blockBase full fullLimit sourceChoices) ≫ full.base = _
  rw [Category.assoc, sparseExtensionLift, WidePullbackCone.IsLimit.lift_base]

private theorem moveThenLift_base : moveThenLift ≫ full.base = stage ≫ baseBool := by
  change sparseExtensionLift (ringArrows (Fin 3)) 2 2 family blockCone
    (stage ≫ baseBool) (fun a ↦ stage ≫ blockBool a) movedBase full fullLimit movedChoices ≫
      full.base = _
  rw [sparseExtensionLift, WidePullbackCone.IsLimit.lift_base]

private def mixedAt (z : Fin 3 ⟶ D Factor) (b : Fin 3) : Factor :=
  (z ≫ coord Factor 2 2 0) b * (z ≫ coord Factor 2 2 1) b

private theorem coord_read (i b : Fin 3) (j : Fin 2) :
    ((stage ≫ legsBool i) ≫ coord Factor 2 2 j) b =
      if b = 1 then factorValues i j else values false 1 j := by
  fin_cases b
  · change (factorPoint false 1 ≫ coord Factor 2 2 j) PUnit.unit = values false 1 j
    exact point_coord _ _ _
  · change (patchFactor i ≫ coord Factor 2 2 j) PUnit.unit = factorValues i j
    exact point_coord _ _ _
  · change (factorPoint false 1 ≫ coord Factor 2 2 j) PUnit.unit = values false 1 j
    exact point_coord _ _ _

private theorem mixed_read (i b : Fin 3) : mixedAt (stage ≫ legsBool i) b =
    if b = 1 then factorValues i 0 * factorValues i 1 else 256 := by
  unfold mixedAt
  rw [coord_read, coord_read]
  split
  · rfl
  · decide

private abbrev omittedReads : Fin 3 → Factor := ![256, 192, 256]
private abbrev blockReads : Fin 3 → Factor := ![256, 320, 256]

example (b : Fin 3) : mixedAt readThenMove b = omittedReads b := by
  rw [readThenMove_leg, mixed_read]
  fin_cases b <;> decide

example (b : Fin 3) : mixedAt moveThenRead b = omittedReads b := by
  rw [moveThenRead_leg, mixed_read]
  fin_cases b <;> decide

example (b : Fin 3) : mixedAt (liftThenMove ≫ full.π 2) b = omittedReads b := by
  rw [liftThenMove_leg, mixed_read]
  fin_cases b <;> decide

example (b : Fin 3) : mixedAt (moveThenLift ≫ full.π 2) b = omittedReads b := by
  rw [moveThenLift_leg, mixed_read]
  fin_cases b <;> decide

private abbrev sharedLabel : family 2 := ⟨0, Or.inl rfl⟩

example (b : Fin 3) :
    mixedAt (liftThenMove ≫ restriction 2 ≫ (blockCone 2).π sharedLabel) b = blockReads b := by
  rw [widePullbackTupleFactorMap_π, liftThenMove_leg, mixed_read]
  fin_cases b <;> decide

example (b : Fin 3) :
    mixedAt (moveThenLift ≫ restriction 2 ≫ (blockCone 2).π sharedLabel) b = blockReads b := by
  rw [widePullbackTupleFactorMap_π, moveThenLift_leg, mixed_read]
  fin_cases b <;> decide

private theorem base_read (b : Fin 3) (j : Fin 2) :
    ((stage ≫ baseBool) ≫ coord Base 2 2 j) b =
      if b = 1 then commonValues j else baseValues j := by
  fin_cases b
  · change (basePoint ≫ coord Base 2 2 j) PUnit.unit = baseValues j
    exact point_coord _ _ _
  · change (commonPoint ≫ coord Base 2 2 j) PUnit.unit = commonValues j
    exact point_coord _ _ _
  · change (basePoint ≫ coord Base 2 2 j) PUnit.unit = baseValues j
    exact point_coord _ _ _

example (b : Fin 3) (j : Fin 2) : ((liftThenMove ≫ full.base) ≫ coord Base 2 2 j) b =
    if b = 1 then commonValues j else baseValues j := by
  rw [liftThenMove_base, base_read]

example (b : Fin 3) (j : Fin 2) : ((moveThenLift ≫ full.base) ≫ coord Base 2 2 j) b =
    if b = 1 then commonValues j else baseValues j := by
  rw [moveThenLift_base, base_read]

private abbrev commuting := widePullbackTupleSparseExtensionFiberEquiv_precomp
  (ringArrows (Fin 3)) 2 2 family blockCone baseBool blockBool blockBase full fullLimit
  step edgeConeOnly edgeLim familyConnected blockAgree blockLimit stage

example : moveThenRead = readThenMove :=
  congrArg (fun c ↦ (c missing).val) (commuting.1 sourcePoint)

example : moveThenLift = liftThenMove := congrArg Subtype.val (commuting.2 sourceChoices)

end HigherTupleWideSparseCoverStageTests
