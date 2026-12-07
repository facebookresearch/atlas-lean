/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroSparseComponentStage
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroSparseComponentChoices
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
# A stage cycle on two incident components

The edge joins blocks zero and one; block two is isolated. All three blocks contain
only label `false`. Precomposing by the cycle moves stage zero to stage one, whose
base is four and whose component values are twelve and eight modulo sixteen.
-/

noncomputable section

open CategoryTheory Limits firstOrderInfinitesimals
open scoped RingObj

namespace SquareZeroSparseComponentStageTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 16
private abbrev F := A × A
private abbrev Stage := Fin 3
private abbrev Block := Fin 3
private abbrev D (X : Type) [CommRing X] := firstOrderInfinitesimals (C := Type) X
private def project : F ⟶ A := ↾Prod.fst
private instance : IsRingHom project where
  zero_hom := rfl
  one_hom := rfl
  add_hom := rfl
  mul_hom := rfl

private abbrev f (_ : Bool) := project
private abbrev blocks (_ : Block) : Set Bool := {false}
private def edges (a b : Block) : Prop := a = 0 ∧ b = 1
private abbrev arrows (S : Set Bool) := fun _ : S ↦ map project
private abbrev W (S : Set Bool) := widePullback (D A) (fun _ : S ↦ D F) (arrows S)
private abbrev overlap (a b : Block) (_ : edges a b) :
    HasWidePullback (D A) (fun _ : (blocks a ∩ blocks b : Set Bool) ↦ D F)
      (arrows (blocks a ∩ blocks b)) := inferInstance

private abbrev select {S V : Set Bool} (h : V ⊆ S) : W S ⟶ W V :=
  WidePullback.lift (arrows := arrows V) (WidePullback.base (arrows S))
    (fun i ↦ WidePullback.π (arrows S) (Set.inclusion h i))
    (fun i ↦ WidePullback.π_arrow (arrows S) (Set.inclusion h i))
private abbrev left (a b : Block) := select (Set.inter_subset_left (s := blocks a) (t := blocks b))
private abbrev right (a b : Block) :=
  select (Set.inter_subset_right (s := blocks a) (t := blocks b))
private abbrev Occ (i : Bool) := {a : Block // i ∈ blocks a}
private abbrev Cmp (i : Bool) := Relation.EqvGen.setoid (fun a b : Occ i ↦ edges a.val b.val)
private abbrev cls (a : Block) : Quotient (Cmp false) := Quotient.mk _ ⟨a, rfl⟩

private theorem marker (i : Bool) {a b : Occ i} (h : (Cmp i).r a b) :
    (a.val = 2) ↔ (b.val = 2) := by
  change Relation.EqvGen _ a b at h
  induction h with
  | rel a b he => rw [he.1, he.2]; decide
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

example : cls 0 ≠ cls 2 := fun h ↦
  (by decide : (0 : Block) ≠ 2) ((marker false (Quotient.exact h)).mpr rfl)

private def turn : Stage ⟶ Stage := ↾fun t ↦ t + 1
private def level (t : Stage) : A := if t = 0 then 0 else if t = 1 then 4 else 8
private def extra (a : Block) (t : Stage) : A := if a = 2 then 8 else if t = 1 then 12 else 0
private theorem levelSq : ∀ t, level t * level t = 0 := by decide
private theorem extraSq : ∀ a t, extra a t * extra a t = 0 := by decide

private def disk {X : Type} [CommRing X] (v : Stage → X) (h : ∀ t, v t * v t = 0) :
    Stage ⟶ D X := lift (↾v) (ConcreteCategory.hom_ext _ _ h)
@[reassoc]
private theorem diskCoord {X : Type} [CommRing X] (v : Stage → X) (h : ∀ t, v t * v t = 0) :
    disk v h ≫ ι X = (↾v) := lift_ι _ _
private abbrev base := disk level levelSq
private def factor (a : Block) : Stage ⟶ D F :=
  disk (fun t ↦ (level t, extra a t)) (fun t ↦ Prod.ext (levelSq t) (extraSq a t))
private theorem factorBase (a : Block) : factor a ≫ map project = base := by
  apply firstOrderInfinitesimals.hom_ext
  rw [Category.assoc, map_ι, factor, diskCoord_assoc, diskCoord]
  rfl

private def native (a : Block) : Stage ⟶ W (blocks a) :=
  WidePullback.lift (arrows := arrows (blocks a)) base (fun _ ↦ factor a) (fun _ ↦ factorBase a)
private theorem nativeBase (a : Block) : native a ≫ WidePullback.base (arrows (blocks a)) = base :=
  WidePullback.lift_base _ _ _ _
private theorem nativeFactor (a : Block) (i : blocks a) :
    native a ≫ WidePullback.π (arrows (blocks a)) i = factor a := WidePullback.lift_π _ _ _ _ _
private theorem agree (a b : Block) (e : edges a b) :
    letI := overlap a b e
    native a ≫ left a b = native b ≫ right a b := by
  obtain ⟨rfl, rfl⟩ := e
  apply WidePullback.hom_ext (arrows (blocks 0 ∩ blocks 1))
  · intro i
    simp only [Category.assoc, WidePullback.lift_π, nativeFactor]
    rfl
  · simp only [Category.assoc, WidePullback.lift_base, nativeBase]

private abbrev Data (b : Stage ⟶ D A) :=
  {p : (∀ a : Block, Stage ⟶ W (blocks a)) //
    (∀ a, p a ≫ WidePullback.base (arrows (blocks a)) = b) ∧
    ∀ a a' (e : edges a a'),
      letI := overlap a a' e
      p a ≫ left a a' = p a' ≫ right a a'}
private abbrev Choices (b : Stage ⟶ D A) :=
  ∀ i : Bool, Quotient (Cmp i) → {y : Stage ⟶ D F // y ≫ map project = b}
private abbrev here := diskWideComponentChoicesEquiv f blocks edges overlap base
private abbrev there := diskWideComponentChoicesEquiv f blocks edges overlap (turn ≫ base)
private abbrev original : Data base := ⟨native, nativeBase, agree⟩
private def moveBlocks (b : Stage ⟶ D A) (d : Data b) : Data (turn ≫ b) :=
  ⟨fun a ↦ turn ≫ d.val a, fun a ↦ by rw [Category.assoc, d.property.1 a],
    fun a a' e ↦ by
      have h := congrArg (turn ≫ ·) (d.property.2 a a' e)
      simpa only [Category.assoc] using h⟩
private def moveChoices (b : Stage ⟶ D A) (c : Choices b) : Choices (turn ≫ b) :=
  fun i q ↦ ⟨turn ≫ (c i q).val, by rw [Category.assoc, (c i q).property]⟩

private theorem factorRead (a : Block) :
    (turn ≫ factor a ≫ ι F) 0 = (4, if a = 2 then 8 else 12) := by
  rw [factor, diskCoord]
  rfl

private theorem forwardRead (a : Block) :
    ((there (moveBlocks base original) false (cls a)).val ≫ ι F) 0 =
      (4, if a = 2 then 8 else 12) ∧
    ((moveChoices base (here original) false (cls a)).val ≫ ι F) 0 =
      (4, if a = 2 then 8 else 12) := by
  constructor
  · change (((turn ≫ native a) ≫ WidePullback.π (arrows (blocks a)) ⟨false, rfl⟩) ≫ ι F) 0 = _
    rw [Category.assoc, Category.assoc, reassoc_of% nativeFactor]
    exact factorRead a
  · change ((turn ≫ (native a ≫ WidePullback.π (arrows (blocks a)) ⟨false, rfl⟩)) ≫ ι F) 0 = _
    rw [nativeFactor]
    simpa only [Category.assoc] using factorRead a

/-- Both forward paths read different component values at the moved stage. -/
example : ((there (moveBlocks base original) false (cls 0)).val ≫ ι F) 0 = (4, 12) ∧
    ((there (moveBlocks base original) false (cls 2)).val ≫ ι F) 0 = (4, 8) ∧
    ((moveChoices base (here original) false (cls 0)).val ≫ ι F) 0 = (4, 12) ∧
    ((moveChoices base (here original) false (cls 2)).val ≫ ι F) 0 = (4, 8) :=
  ⟨(forwardRead 0).1, (forwardRead 2).1, (forwardRead 0).2, (forwardRead 2).2⟩

private def supplied : Choices base := fun i ↦ Quotient.lift
  (fun a : Occ i ↦ ⟨factor a.val, factorBase a.val⟩) (by
    intro a b h
    have eq := marker i h
    apply Subtype.ext
    apply firstOrderInfinitesimals.hom_ext
    simp only [factor, diskCoord]
    apply ConcreteCategory.hom_ext
    intro t
    change (level t, extra a.val t) = (level t, extra b.val t)
    simp only [extra, eq])

private theorem inverseRead (a : Block) :
    (((there.symm (moveChoices base supplied)).val a ≫
      WidePullback.π (arrows (blocks a)) ⟨false, rfl⟩ ≫ ι F) 0) =
        (4, if a = 2 then 8 else 12) ∧
    (((moveBlocks base (here.symm supplied)).val a ≫
      WidePullback.π (arrows (blocks a)) ⟨false, rfl⟩ ≫ ι F) 0) =
        (4, if a = 2 then 8 else 12) := by
  constructor
  · change ((WidePullback.lift (arrows := arrows (blocks a)) (turn ≫ base)
      (fun j ↦ (moveChoices base supplied j.val (Quotient.mk _ ⟨a, j.property⟩)).val)
      (fun j ↦ (moveChoices base supplied j.val (Quotient.mk _ ⟨a, j.property⟩)).property) ≫
        WidePullback.π (arrows (blocks a)) ⟨false, rfl⟩ ≫ ι F) 0) = _
    rw [WidePullback.lift_π_assoc]
    change (turn ≫ factor a ≫ ι F) 0 = _
    exact factorRead a
  · change ((turn ≫ WidePullback.lift (arrows := arrows (blocks a)) base
      (fun j ↦ (supplied j.val (Quotient.mk _ ⟨a, j.property⟩)).val)
      (fun j ↦ (supplied j.val (Quotient.mk _ ⟨a, j.property⟩)).property) ≫
        WidePullback.π (arrows (blocks a)) ⟨false, rfl⟩ ≫ ι F) 0) = _
    rw [WidePullback.lift_π_assoc]
    exact factorRead a

/-- Both inverse paths reconstruct the two original block projections. -/
example : (((there.symm (moveChoices base supplied)).val 0 ≫
    WidePullback.π (arrows (blocks 0)) ⟨false, rfl⟩ ≫ ι F) 0) = (4, 12) ∧
    (((there.symm (moveChoices base supplied)).val 2 ≫
      WidePullback.π (arrows (blocks 2)) ⟨false, rfl⟩ ≫ ι F) 0) = (4, 8) ∧
    (((moveBlocks base (here.symm supplied)).val 0 ≫
      WidePullback.π (arrows (blocks 0)) ⟨false, rfl⟩ ≫ ι F) 0) = (4, 12) ∧
    (((moveBlocks base (here.symm supplied)).val 2 ≫
      WidePullback.π (arrows (blocks 2)) ⟨false, rfl⟩ ≫ ι F) 0) = (4, 8) :=
  ⟨(inverseRead 0).1, (inverseRead 2).1, (inverseRead 0).2, (inverseRead 2).2⟩

/-- The original base at stage zero is zero, while the cycle moves it to four. -/
example : (base ≫ ι A) 0 = 0 ∧
    ((there.symm (moveChoices base supplied)).val 0 ≫
      WidePullback.base (arrows (blocks 0)) ≫ ι A) 0 = 4 ∧
    ((moveBlocks base (here.symm supplied)).val 0 ≫
      WidePullback.base (arrows (blocks 0)) ≫ ι A) 0 = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [diskCoord]
    rfl
  · change ((WidePullback.lift (arrows := arrows (blocks 0)) (turn ≫ base)
      (fun j ↦ (moveChoices base supplied j.val (Quotient.mk _ ⟨0, j.property⟩)).val)
      (fun j ↦ (moveChoices base supplied j.val (Quotient.mk _ ⟨0, j.property⟩)).property) ≫
        WidePullback.base (arrows (blocks 0)) ≫ ι A) 0) = _
    rw [WidePullback.lift_base_assoc, Category.assoc, diskCoord]
    rfl
  · change ((turn ≫ WidePullback.lift (arrows := arrows (blocks 0)) base
      (fun j ↦ (supplied j.val (Quotient.mk _ ⟨0, j.property⟩)).val)
      (fun j ↦ (supplied j.val (Quotient.mk _ ⟨0, j.property⟩)).property) ≫
        WidePullback.base (arrows (blocks 0)) ≫ ι A) 0) = _
    rw [WidePullback.lift_base_assoc, diskCoord]
    rfl

example : there (moveBlocks base original) = moveChoices base (here original) :=
  (diskWideComponentChoicesEquiv_precomp f blocks edges overlap base turn).1 original

end SquareZeroSparseComponentStageTests
