/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorFamily
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
The three two-factor selections of cubic-zero pairs in `ZMod 512` have a common nonzero
base pair in `ZMod 16`. Each pair of distinct selections intersects in exactly one factor.
The empty family over an empty set of factors still retains the same base pair.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleWidePullbackFactorFamilyTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Base := ZMod 16
private abbrev Factor := ZMod 512
private abbrev T := 𝟙_ Type
private abbrev D (R : Type) [CommRing R] := higherInfinitesimalsTuple R 2 2
private abbrev quotient : Factor →+* Base := ZMod.castHom (by decide : 16 ∣ 512) Base

private def ringArrow : CommRingObjCat.mk Factor ⟶ CommRingObjCat.mk Base where
  hom := ↾fun x ↦ quotient x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ quotient.map_zero)
      add_hom := ConcreteCategory.hom_ext _ _ (fun ab ↦ quotient.map_add ab.1 ab.2)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ quotient.map_one)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun ab ↦ quotient.map_mul ab.1 ab.2) }

private abbrev ringArrows (J : Type) (_ : J) := ringArrow
private abbrev arrows (J : Type) := fun j ↦ map 2 2 (ringArrows J j)
private abbrev diagram (J : Type) :=
  WidePullbackShape.wideCospan (D Base) (fun _ : J ↦ D Factor) (arrows J)
private abbrev cone (J : Type) : WidePullbackCone (arrows J) := limit.cone (diagram J)
private abbrev limiting (J : Type) : IsLimit (cone J) := limit.isLimit _

private abbrev select {J K : Type} (choose : K → J) :=
  widePullbackTupleFactorMap (ringArrows J) choose 2 2 (cone J) (cone K) (limiting K)

private def point {R : Type} [CommRing R] (a : Fin 2 → R)
    (ha : ∀ i j k, a i * a j * a k = 0) : T ⟶ D R :=
  lift R 2 2 (fun i ↦ ↾fun _ ↦ a i) (by
    intro word
    rw [Fin.prod_univ_three]
    exact ConcreteCategory.hom_ext _ _ (fun _ ↦ ha (word 0) (word 1) (word 2)))

private theorem point_coord {R : Type} [CommRing R] (a : Fin 2 → R)
    (ha : ∀ i j k, a i * a j * a k = 0) (j : Fin 2) :
    (point a ha ≫ coord R 2 2 j) PUnit.unit = a j :=
  ConcreteCategory.congr_hom (lift_coord R 2 2 _ _ j) PUnit.unit

private def baseValues : Fin 2 → Base := ![8, 0]
private def values (bad : Bool) : Fin 3 → Fin 2 → Factor :=
  ![![8, 48], ![24, if bad then 16 else 32], ![40, 16]]
private theorem cubicBase : ∀ i j k, baseValues i * baseValues j * baseValues k = 0 := by decide
private theorem cubic : ∀ bad a i j k,
    values bad a i * values bad a j * values bad a k = 0 := by decide
private theorem reduction : ∀ bad a j, quotient (values bad a j) = baseValues j := by decide
private abbrev basePoint := point baseValues cubicBase
private abbrev factorPoint (bad : Bool) (a : Fin 3) := point (values bad a) (cubic bad a)

private theorem point_over (bad : Bool) (a : Fin 3) :
    factorPoint bad a ≫ map 2 2 ringArrow = basePoint := by
  apply hom_ext Base 2 2
  intro j
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  rw [Category.assoc, map_coord, ← Category.assoc]
  change quotient ((factorPoint bad a ≫ coord Factor 2 2 j) PUnit.unit) = _
  rw [point_coord, point_coord]
  exact reduction bad a j

private def input {J : Type} (label : J → Fin 3) (bad : Bool) : T ⟶ (cone J).pt :=
  WidePullbackCone.IsLimit.lift (limiting J) basePoint (fun j ↦ factorPoint bad (label j))
    (fun j ↦ point_over bad (label j))

private theorem input_base {J : Type} (label : J → Fin 3) (bad : Bool) :
    input label bad ≫ (cone J).base = basePoint :=
  WidePullbackCone.IsLimit.lift_base (limiting J) _ _ _

private theorem input_factor {J : Type} (label : J → Fin 3) (bad : Bool) (j : J) :
    input label bad ≫ (cone J).π j = factorPoint bad (label j) :=
  WidePullbackCone.IsLimit.lift_π (limiting J) _ _ _ j

private def blocks (a : Fin 3) : Set (Fin 3) := {i | i ≠ a}
private abbrev piece (a : Fin 3) := cone (blocks a)
private abbrev pieceLimit (a : Fin 3) := limiting (blocks a)
private abbrev overlap (a b : Fin 3) := cone ↥(blocks a ∩ blocks b)
private abbrev overlapLimit (a b : Fin 3) := limiting ↥(blocks a ∩ blocks b)
private abbrev full := cone (Fin 3)
private abbrev fullLimit := limiting (Fin 3)
private abbrev incl (a : Fin 3) : blocks a → Fin 3 := Subtype.val
private abbrev left (a b : Fin 3) (i : (blocks a ∩ blocks b : Set (Fin 3))) : blocks a :=
  ⟨i, i.property.1⟩
private abbrev right (a b : Fin 3) (i : (blocks a ∩ blocks b : Set (Fin 3))) : blocks b :=
  ⟨i, i.property.2⟩

private theorem memBlock (i a : Fin 3) (h : i ≠ a) : i ∈ blocks a := h

private theorem cover : ∀ i, ∃ a, i ∈ blocks a := by
  intro i
  fin_cases i
  · exact ⟨1, memBlock 0 1 (by decide)⟩
  · exact ⟨2, memBlock 1 2 (by decide)⟩
  · exact ⟨0, memBlock 2 0 (by decide)⟩

private abbrev comparison : (T ⟶ full.pt) ≃
    WideTupleFactorFamilyData (ringArrows (Fin 3)) 2 2 blocks piece overlap overlapLimit T :=
  widePullbackTupleFactorFamilyEquiv (ringArrows (Fin 3)) 2 2 blocks piece overlap overlapLimit
    cover full fullLimit pieceLimit

private def localInput (a : Fin 3) : T ⟶ (piece a).pt := input (incl a) false

private def datum :
    WideTupleFactorFamilyData (ringArrows (Fin 3)) 2 2 blocks piece overlap overlapLimit T where
  base := basePoint
  point := localInput
  point_base a := input_base (incl a) false
  point_overlap a b := by
    change localInput a ≫ select (left a b) = localInput b ≫ select (right a b)
    apply WidePullbackCone.IsLimit.hom_ext (overlapLimit a b)
    · rw [Category.assoc, Category.assoc, widePullbackTupleFactorMap_base,
        widePullbackTupleFactorMap_base]
      exact (input_base (incl a) false).trans (input_base (incl b) false).symm
    · intro j
      rw [Category.assoc, Category.assoc, widePullbackTupleFactorMap_π,
        widePullbackTupleFactorMap_π]
      exact (input_factor (incl a) false (left a b j)).trans
        (input_factor (incl b) false (right a b j)).symm

private def mixed (z : T ⟶ D Factor) : Factor :=
  (z ≫ coord Factor 2 2 0) PUnit.unit * (z ≫ coord Factor 2 2 1) PUnit.unit

-- Evaluate the original restrictions on the native total stage point.
private theorem forward (a : Fin 3) (j : blocks a) :
    (comparison (input id false)).point a ≫ (piece a).π j = factorPoint false j := by
  change (input id false ≫ select (incl a)) ≫ (piece a).π j = _
  rw [Category.assoc, widePullbackTupleFactorMap_π]
  exact input_factor id false j.val

example : mixed ((comparison (input id false)).point 0 ≫
      (piece 0).π ⟨1, memBlock 1 0 (by decide)⟩) = 256 ∧
    mixed ((comparison (input id false)).point 1 ≫
      (piece 1).π ⟨2, memBlock 2 1 (by decide)⟩) = 128 ∧
    mixed ((comparison (input id false)).point 2 ≫
      (piece 2).π ⟨0, memBlock 0 2 (by decide)⟩) = 384 := by
  rw [forward, forward, forward]
  simp only [mixed, point_coord]
  decide

-- The native lift in the inverse reads the actual supplied point of the chosen piece.
private theorem backward (i : Fin 3) : comparison.symm datum ≫ full.π i = factorPoint false i := by
  change glueFamily (ringArrows (Fin 3)) 2 2 blocks piece overlap overlapLimit
    cover full fullLimit datum ≫ full.π i = _
  rw [glueFamily, WidePullbackCone.IsLimit.lift_π]
  unfold chosenLeg
  exact input_factor (incl (Classical.choose (cover i))) false
    ⟨i, Classical.choose_spec (cover i)⟩

example : mixed (comparison.symm datum ≫ full.π 0) = 384 ∧
    mixed (comparison.symm datum ≫ full.π 1) = 256 ∧
    mixed (comparison.symm datum ≫ full.π 2) = 128 := by
  rw [backward, backward, backward]
  simp only [mixed, point_coord]
  decide

private abbrev common : (blocks 0 ∩ blocks 2 : Set (Fin 3)) :=
  ⟨1, memBlock 1 0 (by decide), memBlock 1 2 (by decide)⟩

example : (input (incl 0) true ≫ (piece 0).base) = localInput 2 ≫ (piece 2).base :=
  (input_base (incl 0) true).trans (input_base (incl 2) false).symm

-- Changing the shared factor in one block, without changing its base, breaks compatibility.
example : input (incl 0) true ≫ select (left 0 2) ≠ localInput 2 ≫ select (right 0 2) := by
  intro h
  have bad := congrArg (fun z : T ⟶ (overlap 0 2).pt ↦ mixed (z ≫ (overlap 0 2).π common)) h
  simp only [Category.assoc, widePullbackTupleFactorMap_π, localInput] at bad
  rw [input_factor (incl 0) true (left 0 2 common),
    input_factor (incl 2) false (right 0 2 common)] at bad
  simp only [mixed, point_coord] at bad
  exact (by decide : values true 1 0 * values true 1 1 ≠
    values false 1 0 * values false 1 1) bad

private abbrev noBlocks (_ : Fin 0) : Set (Fin 0) := ∅
private abbrev noPiece (a : Fin 0) := cone (noBlocks a)
private abbrev noPieceLimit (a : Fin 0) := limiting (noBlocks a)
private abbrev noOverlap (a b : Fin 0) := cone ↥(noBlocks a ∩ noBlocks b)
private abbrev noOverlapLimit (a b : Fin 0) := limiting ↥(noBlocks a ∩ noBlocks b)
private theorem noCover : ∀ i : Fin 0, ∃ a, i ∈ noBlocks a := fun i ↦ isEmptyElim i
private abbrev emptyComparison : (T ⟶ (cone (Fin 0)).pt) ≃
    WideTupleFactorFamilyData (ringArrows (Fin 0)) 2 2 noBlocks noPiece noOverlap
      noOverlapLimit T :=
  widePullbackTupleFactorFamilyEquiv (ringArrows (Fin 0)) 2 2 noBlocks noPiece noOverlap
    noOverlapLimit noCover (cone (Fin 0)) (limiting (Fin 0)) noPieceLimit

private def emptyData :
    WideTupleFactorFamilyData (ringArrows (Fin 0)) 2 2 noBlocks noPiece noOverlap
      noOverlapLimit T :=
  ⟨basePoint, isEmptyElim, fun a ↦ isEmptyElim a, fun a ↦ isEmptyElim a⟩

example : ((emptyComparison.symm emptyData ≫ (cone (Fin 0)).base) ≫
    coord Base 2 2 0) PUnit.unit = 8 := by
  change ((glueFamily (ringArrows (Fin 0)) 2 2 noBlocks noPiece noOverlap noOverlapLimit
    noCover (cone (Fin 0)) (limiting (Fin 0)) emptyData ≫ (cone (Fin 0)).base) ≫
    coord Base 2 2 0) PUnit.unit = _
  rw [glueFamily, WidePullbackCone.IsLimit.lift_base]
  change (basePoint ≫ coord Base 2 2 0) PUnit.unit = _
  rw [point_coord]
  decide

example : ((emptyComparison (input (isEmptyElim : Fin 0 → Fin 3) false)).base ≫
    coord Base 2 2 0) PUnit.unit = 8 := by
  change ((input (isEmptyElim : Fin 0 → Fin 3) false ≫ (cone (Fin 0)).base) ≫
    coord Base 2 2 0) PUnit.unit = _
  rw [input_base, point_coord]
  decide

end HigherTupleWidePullbackFactorFamilyTests
