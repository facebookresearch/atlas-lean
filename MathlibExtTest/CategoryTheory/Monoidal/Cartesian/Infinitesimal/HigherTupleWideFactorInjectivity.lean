/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWideFactorInjectivity
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
Two tuples with the same nonzero base and different lifts in an omitted factor
have equal selected images. Repetition alone does not obstruct injectivity if
every factor is detected.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleWideFactorInjectivityTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Base := ZMod 8
private abbrev Factor := ZMod 64
private abbrev T := 𝟙_ Type
private abbrev D (S : Type) [CommRing S] := higherInfinitesimalsTuple S 2 2
private abbrev quotient : Factor →+* Base := ZMod.castHom (by decide : 8 ∣ 64) Base

private def internalMap {A B : Type} [CommRing A] [CommRing B] (r : A →+* B) :
    CommRingObjCat.mk A ⟶ CommRingObjCat.mk B where
  hom := ↾fun x ↦ r x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ r.map_zero)
      add_hom := ConcreteCategory.hom_ext _ _ (fun ab ↦ r.map_add ab.1 ab.2)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ r.map_one)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun ab ↦ r.map_mul ab.1 ab.2) }

private def point {S : Type} [CommRing S] (a : Fin 2 → S)
    (ha : ∀ i j k, a i * a j * a k = 0) : T ⟶ D S :=
  lift S 2 2 (fun i ↦ ↾fun _ ↦ a i) (by
    intro word
    rw [Fin.prod_univ_three]
    exact ConcreteCategory.hom_ext _ _ (fun _ ↦ ha (word 0) (word 1) (word 2)))

private theorem point_read {S : Type} [CommRing S] (a : Fin 2 → S)
    (ha : ∀ i j k, a i * a j * a k = 0) (j : Fin 2) :
    (point a ha ≫ coord S 2 2 j) PUnit.unit = a j :=
  ConcreteCategory.congr_hom (lift_coord S 2 2 _ _ j) PUnit.unit

private abbrev arrows (_ : Bool) : CommRingObjCat.mk Factor ⟶ CommRingObjCat.mk Base :=
  internalMap quotient
private abbrev tupleArrows (i : Bool) := map 2 2 (arrows i)
private abbrev sourceDiagram := WidePullbackShape.wideCospan (D Base)
  (fun _ : Bool ↦ D Factor) tupleArrows
private abbrev sourceCone : WidePullbackCone tupleArrows := limit.cone sourceDiagram
private abbrev sourceLimit : IsLimit sourceCone := limit.isLimit sourceDiagram

private abbrev targetDiagram {J : Type} (choose : J → Bool) :=
  WidePullbackShape.wideCospan (D Base) (fun _ : J ↦ D Factor) (fun j ↦ tupleArrows (choose j))
private abbrev targetCone {J : Type} (choose : J → Bool) :
    WidePullbackCone (fun j ↦ tupleArrows (choose j)) := limit.cone (targetDiagram choose)
private abbrev targetLimit {J : Type} (choose : J → Bool) : IsLimit (targetCone choose) :=
  limit.isLimit (targetDiagram choose)
private abbrev selection {J : Type} (choose : J → Bool) : sourceCone.pt ⟶ (targetCone choose).pt :=
  widePullbackTupleFactorMap arrows choose 2 2 sourceCone (targetCone choose) (targetLimit choose)

private def baseValues (_ : Fin 2) : Base := 4
private def factorValues (variant i : Bool) : Fin 2 → Factor :=
  if i then (if variant then ![12, 28] else ![12, 20]) else ![4, 12]
private theorem baseWords : ∀ j l m, baseValues j * baseValues l * baseValues m = 0 := by decide
private theorem factorWords :
    ∀ v i j l m, factorValues v i j * factorValues v i l * factorValues v i m = 0 := by decide
private theorem residue : ∀ v i j, quotient (factorValues v i j) = baseValues j := by decide

private abbrev basePoint := point baseValues baseWords
private abbrev factorPoint (variant i : Bool) :=
  point (factorValues variant i) (factorWords variant i)

private theorem compatible (variant i : Bool) :
    factorPoint variant i ≫ tupleArrows i = basePoint := by
  apply hom_ext Base 2 2
  intro j
  apply ConcreteCategory.hom_ext
  intro u
  cases u
  rw [Category.assoc, map_coord, ← Category.assoc]
  change quotient ((factorPoint variant i ≫ coord Factor 2 2 j) PUnit.unit) = _
  rw [point_read, point_read]
  exact residue variant i j

private def sourcePoint (variant : Bool) : T ⟶ sourceCone.pt :=
  WidePullbackCone.IsLimit.lift sourceLimit basePoint (factorPoint variant) (compatible variant)

private theorem sourceBase (variant : Bool) :
    sourcePoint variant ≫ WidePullbackCone.base sourceCone = basePoint :=
  WidePullbackCone.IsLimit.lift_base sourceLimit _ _ _

private theorem sourceFactor (variant i : Bool) :
    sourcePoint variant ≫ WidePullbackCone.π sourceCone i = factorPoint variant i :=
  WidePullbackCone.IsLimit.lift_π sourceLimit _ _ _ i

section Readback

variable {J : Type} (choose : J → Bool)

private theorem selectedBase (variant : Bool) :
    sourcePoint variant ≫ selection choose ≫ WidePullbackCone.base (targetCone choose) =
      basePoint := by
  have h : selection choose ≫ WidePullbackCone.base (targetCone choose) =
      WidePullbackCone.base sourceCone :=
    WidePullbackCone.IsLimit.lift_base (targetLimit choose) _ _ _
  rw [h, sourceBase]

private theorem selectedFactor (variant : Bool) (j : J) :
    sourcePoint variant ≫ selection choose ≫ WidePullbackCone.π (targetCone choose) j =
      factorPoint variant (choose j) := by
  have h : selection choose ≫ WidePullbackCone.π (targetCone choose) j =
      WidePullbackCone.π sourceCone (choose j) :=
    WidePullbackCone.IsLimit.lift_π (targetLimit choose) _ _ _ j
  rw [h, sourceFactor]

private theorem readFactor (variant : Bool) (j : J) (l : Fin 2) :
    (sourcePoint variant ≫ selection choose ≫ WidePullbackCone.π (targetCone choose) j ≫
      coord Factor 2 2 l) PUnit.unit = factorValues variant (choose j) l := by
  let projection : (targetCone choose).pt ⟶ D Factor := WidePullbackCone.π (targetCone choose) j
  let coordinate : D Factor ⟶ Factor := coord Factor 2 2 l
  have h : sourcePoint variant ≫ selection choose ≫ projection ≫ coordinate =
      factorPoint variant (choose j) ≫ coordinate := by
    calc
      _ = (sourcePoint variant ≫ selection choose ≫ projection) ≫ coordinate := by
        simp only [Category.assoc]
      _ = _ := congrArg (fun a : T ⟶ D Factor ↦ a ≫ coordinate) (selectedFactor choose variant j)
  exact (ConcreteCategory.congr_hom h PUnit.unit).trans (point_read _ _ l)

end Readback

private abbrev repeatFirst (_ : Fin 2) : Bool := false

/-- Independently computed base coordinates for both points in the collision. -/
example (variant : Bool) (j : Fin 2) :
    (sourcePoint variant ≫ selection repeatFirst ≫ WidePullbackCone.base (targetCone repeatFirst) ≫
      coord Base 2 2 j) PUnit.unit = 4 := by
  let projection := WidePullbackCone.base (targetCone repeatFirst)
  let coordinate := coord Base 2 2 j
  have h : sourcePoint variant ≫ selection repeatFirst ≫ projection ≫ coordinate =
      basePoint ≫ coordinate := by
    calc
      _ = (sourcePoint variant ≫ selection repeatFirst ≫ projection) ≫ coordinate := by
        simp only [Category.assoc]
      _ = _ := congrArg (fun a : T ⟶ D Base ↦ a ≫ coordinate) (selectedBase repeatFirst variant)
  exact (ConcreteCategory.congr_hom h PUnit.unit).trans (point_read _ _ j)

/-- Both selected copies keep the nonzero mixed value of either source point. -/
example (variant : Bool) (j : Fin 2) :
    (sourcePoint variant ≫ selection repeatFirst ≫ WidePullbackCone.π (targetCone repeatFirst) j ≫
      coord Factor 2 2 0) PUnit.unit *
    (sourcePoint variant ≫ selection repeatFirst ≫ WidePullbackCone.π (targetCone repeatFirst) j ≫
      coord Factor 2 2 1) PUnit.unit = 48 := by
  rw [readFactor, readFactor]
  change factorValues variant false 0 * factorValues variant false 1 = 48
  decide +revert

private theorem source_read (variant i : Bool) (j : Fin 2) :
    (sourcePoint variant ≫ WidePullbackCone.π sourceCone i ≫ coord Factor 2 2 j) PUnit.unit =
      factorValues variant i j := by
  rw [← Category.assoc, sourceFactor, point_read]

/-- Changing only the omitted lift produces a genuine collision under the actual map. -/
example : sourcePoint false PUnit.unit ≠ sourcePoint true PUnit.unit ∧
    selection repeatFirst (sourcePoint false PUnit.unit) =
      selection repeatFirst (sourcePoint true PUnit.unit) := by
  constructor
  · intro h
    have hread := congrArg (fun x : sourceCone.pt ↦
      coord Factor 2 2 1 (WidePullbackCone.π sourceCone true x)) h
    change (sourcePoint false ≫ WidePullbackCone.π sourceCone true ≫ coord Factor 2 2 1)
        PUnit.unit =
      (sourcePoint true ≫ WidePullbackCone.π sourceCone true ≫ coord Factor 2 2 1)
        PUnit.unit at hread
    rw [source_read, source_read] at hread
    exact (by decide : (20 : Factor) ≠ 28) hread
  · have h : sourcePoint false ≫ selection repeatFirst =
        sourcePoint true ≫ selection repeatFirst := by
      apply WidePullbackCone.IsLimit.hom_ext (targetLimit repeatFirst)
      · rw [Category.assoc, Category.assoc, selectedBase, selectedBase]
      · intro j
        rw [Category.assoc, Category.assoc, selectedFactor, selectedFactor]
        rfl
    exact ConcreteCategory.congr_hom h PUnit.unit

private def allWithRepeat (j : Fin 3) : Bool := ![false, false, true] j

/-- A repeated selector that covers both factors is injective on the actual pullback. -/
example : Function.Injective (fun x ↦ selection allWithRepeat x) := by
  apply (injective_widePullbackTupleFactorMap_iff arrows allWithRepeat 2 2 sourceCone sourceLimit
    (targetCone allWithRepeat) (targetLimit allWithRepeat)).2
  intro _ i omitted
  cases i
  · exact (omitted 0 rfl).elim
  · exact (omitted 2 rfl).elim

end HigherTupleWideFactorInjectivityTests
