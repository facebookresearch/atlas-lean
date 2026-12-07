/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorFamily
import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorFamilyNaturality
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorFamily

/-! On the Boolean stage, the nonidentity involution interchanges two distinct
higher-tuple values. Both paths retain the original nonzero base. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleWidePullbackFactorFamilyNaturalityTests

open HigherTupleWidePullbackFactorFamilyTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private def flip : Bool ⟶ Bool := ↾Bool.not

private def stagePoint {R : Type} [CommRing R] (a : Bool → Fin 2 → R)
    (ha : ∀ t i j k, a t i * a t j * a t k = 0) : Bool ⟶ D R :=
  lift R 2 2 (fun i ↦ ↾fun t ↦ a t i) (by
    intro word
    rw [Fin.prod_univ_three]
    exact ConcreteCategory.hom_ext _ _ fun t ↦ ha t (word 0) (word 1) (word 2))

private theorem stageCoord {R : Type} [CommRing R] (a : Bool → Fin 2 → R)
    (ha : ∀ t i j k, a t i * a t j * a t k = 0) (j : Fin 2) (t : Bool) :
    (stagePoint a ha ≫ coord R 2 2 j) t = a t j :=
  ConcreteCategory.congr_hom (lift_coord R 2 2 _ _ j) t

private abbrev stageBase : Bool ⟶ D Base := stagePoint (fun _ ↦ baseValues) (fun _ ↦ cubicBase)
private abbrev stageFactor (rev : Bool) (i : Fin 3) : Bool ⟶ D Factor :=
  stagePoint (fun t ↦ values (t != rev) i) (fun t ↦ cubic (t != rev) i)

private theorem stageOver (rev : Bool) (i : Fin 3) :
    stageFactor rev i ≫ map 2 2 ringArrow = stageBase := by
  apply hom_ext Base 2 2
  intro j
  apply ConcreteCategory.hom_ext
  intro t
  rw [Category.assoc, map_coord, ← Category.assoc]
  change quotient ((stageFactor rev i ≫ coord Factor 2 2 j) t) = _
  rw [stageCoord, stageCoord]
  exact reduction (t != rev) i j

private def stageInput {J : Type} (label : J → Fin 3) (rev : Bool) : Bool ⟶ (cone J).pt :=
  WidePullbackCone.IsLimit.lift (limiting J) stageBase
    (fun j ↦ stageFactor rev (label j)) (fun j ↦ stageOver rev (label j))

private theorem stageInput_base {J : Type} (label : J → Fin 3) (rev : Bool) :
    stageInput label rev ≫ (cone J).base = stageBase :=
  WidePullbackCone.IsLimit.lift_base (limiting J) _ _ _

private theorem stageInput_factor {J : Type} (label : J → Fin 3) (rev : Bool) (j : J) :
    stageInput label rev ≫ (cone J).π j = stageFactor rev (label j) :=
  WidePullbackCone.IsLimit.lift_π (limiting J) _ _ _ j

private def stageData (rev : Bool) :
    WideTupleFactorFamilyData (ringArrows (Fin 3)) 2 2 blocks piece overlap overlapLimit Bool where
  base := stageBase
  point a := stageInput (incl a) rev
  point_base a := stageInput_base (incl a) rev
  point_overlap a b := by
    change stageInput (incl a) rev ≫ select (left a b) =
      stageInput (incl b) rev ≫ select (right a b)
    apply WidePullbackCone.IsLimit.hom_ext (overlapLimit a b)
    · simp only [Category.assoc, widePullbackTupleFactorMap_base]
      exact (stageInput_base (incl a) rev).trans (stageInput_base (incl b) rev).symm
    · intro j
      simp only [Category.assoc, widePullbackTupleFactorMap_π]
      exact (stageInput_factor (incl a) rev (left a b j)).trans
        (stageInput_factor (incl b) rev (right a b j)).symm

private abbrev P := wideTupleFactorFamilyPresheaf (ringArrows (Fin 3)) 2 2
  blocks piece overlap overlapLimit
private abbrev cmp := wideTupleFactorFamilyYonedaIso (ringArrows (Fin 3)) 2 2
  blocks piece overlap overlapLimit cover full fullLimit pieceLimit
private abbrev before :=
  cmp.hom.app (op Bool) ((yoneda.obj full.pt).map flip.op (stageInput id false))
private abbrev after := P.map flip.op (cmp.hom.app (op Bool) (stageInput id false))
private abbrev factorOne : blocks 0 := ⟨1, memBlock 1 0 (by decide)⟩

private def readMixed (z : Bool ⟶ D Factor) (t : Bool) : Factor :=
  (z ≫ coord Factor 2 2 0) t * (z ≫ coord Factor 2 2 1) t

private theorem restrictedFactor :
    before.point 0 ≫ (piece 0).π factorOne = flip ≫ stageFactor false 1 := by
  change ((flip ≫ stageInput id false) ≫ select (incl 0)) ≫ (piece 0).π factorOne = _
  simp only [Category.assoc, widePullbackTupleFactorMap_π]
  rw [stageInput_factor id false 1]
  rfl

private theorem factorAfter :
    after.point 0 ≫ (piece 0).π factorOne = flip ≫ stageFactor false 1 := by
  change (flip ≫ stageInput id false ≫ select (incl 0)) ≫ (piece 0).π factorOne = _
  simp only [Category.assoc, widePullbackTupleFactorMap_π]
  rw [stageInput_factor id false 1]
  rfl

example : before = after :=
  ConcreteCategory.congr_hom (cmp.hom.naturality flip.op) (stageInput id false)

example : readMixed (before.point 0 ≫ (piece 0).π factorOne) false = 384 ∧
    readMixed (after.point 0 ≫ (piece 0).π factorOne) true = 256 := by
  rw [restrictedFactor, factorAfter]
  simp only [readMixed]
  change (stageFactor false 1 ≫ coord Factor 2 2 0) true *
      (stageFactor false 1 ≫ coord Factor 2 2 1) true = 384 ∧
    (stageFactor false 1 ≫ coord Factor 2 2 0) false *
      (stageFactor false 1 ≫ coord Factor 2 2 1) false = 256
  simp only [stageCoord]
  decide

private theorem inverseFactor (rev : Bool) (i : Fin 3) :
    cmp.inv.app (op Bool) (stageData rev) ≫ full.π i = stageFactor rev i := by
  change glueFamily (ringArrows (Fin 3)) 2 2 blocks piece overlap overlapLimit
    cover full fullLimit (stageData rev) ≫ full.π i = _
  rw [glueFamily, WidePullbackCone.IsLimit.lift_π]
  unfold chosenLeg
  exact stageInput_factor (incl (Classical.choose (cover i))) rev
    ⟨i, Classical.choose_spec (cover i)⟩

example : readMixed (cmp.inv.app (op Bool) (stageData false) ≫ full.π 1) false = 256 ∧
    readMixed (cmp.inv.app (op Bool) (stageData true) ≫ full.π 1) false = 384 := by
  rw [inverseFactor false 1, inverseFactor true 1]
  simp only [readMixed, stageCoord]
  decide

example : (after.base ≫ coord Base 2 2 0) true = 8 ∧
    (before.base ≫ coord Base 2 2 0) false = 8 := by
  have hb : stageInput id false ≫ full.base = stageBase := stageInput_base id false
  change ((flip ≫ stageInput id false ≫ full.base) ≫ coord Base 2 2 0) true = 8 ∧
    (((flip ≫ stageInput id false) ≫ full.base) ≫ coord Base 2 2 0) false = 8
  simp only [Category.assoc, hb]
  change (stageBase ≫ coord Base 2 2 0) false = 8 ∧ (stageBase ≫ coord Base 2 2 0) true = 8
  simp only [stageCoord]
  decide

private abbrev emptyP := wideTupleFactorFamilyPresheaf (ringArrows (Fin 0)) 2 2
  noBlocks noPiece noOverlap noOverlapLimit
private abbrev emptyCmp := wideTupleFactorFamilyYonedaIso (ringArrows (Fin 0)) 2 2
  noBlocks noPiece noOverlap noOverlapLimit noCover (cone (Fin 0)) (limiting (Fin 0)) noPieceLimit

private def emptyStage : emptyP.obj (op Bool) :=
  ⟨stageBase, isEmptyElim, fun a ↦ isEmptyElim a, fun a ↦ isEmptyElim a⟩

example : ((emptyCmp.inv.app (op Bool) (emptyP.map flip.op emptyStage) ≫ (cone (Fin 0)).base) ≫
    coord Base 2 2 0) false = 8 := by
  change ((glueFamily (ringArrows (Fin 0)) 2 2 noBlocks noPiece noOverlap noOverlapLimit
    noCover (cone (Fin 0)) (limiting (Fin 0)) (emptyP.map flip.op emptyStage) ≫
    (cone (Fin 0)).base) ≫
    coord Base 2 2 0) false = _
  unfold glueFamily
  rw [WidePullbackCone.IsLimit.lift_base]
  change (stageBase ≫ coord Base 2 2 0) true = _
  rw [stageCoord]
  decide

end HigherTupleWidePullbackFactorFamilyNaturalityTests
