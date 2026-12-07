/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideFactorSlice
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
# A three-block square-zero equalizer in the slice

Each block omits a different factor. The blocks have base four modulo sixteen,
and the shared factor values can agree or disagree without changing that base.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped AddMonObj RingObj

namespace SquareZeroWideFactorSliceTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 16
private abbrev F := A × A
private abbrev Labels := Fin 3
private abbrev D (U : Type) [CommRing U] := firstOrderInfinitesimals (C := Type) U
private def projection : F ⟶ A := ↾Prod.fst
private instance : IsRingHom projection where
  zero_hom := rfl
  one_hom := rfl
  add_hom := rfl
  mul_hom := rfl

private abbrev arrows (_ : Labels) := projection
private abbrev blocks (a : Labels) : Set Labels := {i | i ≠ a}
private theorem cover : ∀ i : Labels, ∃ a : Labels, i ∈ blocks a := by decide
private abbrev diskArrows (J : Type) := fun _ : J ↦ map projection

local notation "diskLegs[" U "]" => (fun i : U ↦ map (arrows (Subtype.val i)))
local notation "pieces" => (fun a : Labels ↦ Over.mk (WidePullback.base diskLegs[blocks a]))
local notation "overlaps" =>
  (fun pair : Labels × Labels ↦ Over.mk (WidePullback.base
    diskLegs[(blocks (_root_.Prod.fst pair) ∩ blocks (_root_.Prod.snd pair) : Set Labels)]))
private abbrev restrictions := diskWideSliceOverlapMaps arrows blocks
private abbrev isLimitFork := diskWideSliceIsLimit arrows blocks cover

private def disk {U : Type} [CommRing U] (a : U) (ha : a * a = 0) : PUnit ⟶ D U :=
  lift (↾fun _ ↦ a) (ConcreteCategory.ext_apply fun _ ↦ ha)

private theorem disk_coord {U : Type} [CommRing U] (a : U) (ha : a * a = 0) :
    disk a ha ≫ ι U = (↾fun _ ↦ a) := lift_ι _ _

private theorem sq4 : (4 : A) * 4 = 0 := by decide
private abbrev stage := Over.mk (disk 4 sq4)
private def value (i : Labels) : A := ![8, 12, 4] i
private theorem value_sq : ∀ i, value i * value i = 0 := by decide
private def changed (i : Labels) : A := if i = 1 then 8 else value i
private theorem changed_sq : ∀ i, changed i * changed i = 0 := by decide

private def localPoint (a : Labels) (values : Labels → A)
    (hv : ∀ i, values i * values i = 0) : stage ⟶ pieces a := by
  let legs (i : blocks a) := disk (4, values i.val) (Prod.ext sq4 (hv i.val))
  have compatible (i : blocks a) : legs i ≫ map projection = disk 4 sq4 := by
    apply firstOrderInfinitesimals.hom_ext
    simp only [legs, Category.assoc, map_ι, reassoc_of% disk_coord, disk_coord]
    rfl
  exact Over.homMk (WidePullback.lift (arrows := diskArrows (blocks a)) _ legs compatible)
    (WidePullback.lift_base _ _ _ _)

private theorem local_factor (a : Labels) (values : Labels → A)
    (hv : ∀ i, values i * values i = 0) (i : blocks a) :
    (localPoint a values hv).left ≫ WidePullback.π (diskArrows (blocks a)) i =
      disk (4, values i.val) (Prod.ext sq4 (hv i.val)) := by
  unfold localPoint
  exact WidePullback.lift_π _ _ _ _ _

private abbrev good := Pi.lift fun a ↦ localPoint a value value_sq
private abbrev bad := Pi.lift fun a ↦
  if a = 2 then localPoint a changed changed_sq else localPoint a value value_sq

private theorem compatible : good ≫ restrictions.1 = good ≫ restrictions.2 := by
  apply Pi.hom_ext
  intro pair
  simp only [diskWideSliceOverlapMaps, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc]
  apply Over.OverMorphism.ext
  apply WidePullback.hom_ext (diskArrows ((blocks pair.1 ∩ blocks pair.2 : Set Labels)))
  · intro i
    simp only [Over.comp_left, Over.homMk_left, Category.assoc, WidePullback.lift_π, local_factor]
  · exact (Over.w _).trans (Over.w _).symm

private abbrev glued : stage ⟶ Over.mk (WidePullback.base (diskArrows Labels)) :=
  isLimitFork.lift (Fork.ofι good compatible)

private abbrev selectBlock (a : Labels) :
    Over.mk (WidePullback.base (diskArrows Labels)) ⟶ pieces a :=
  Over.homMk (WidePullback.lift (arrows := diskArrows (blocks a))
    (WidePullback.base (diskArrows Labels))
    (fun i ↦ WidePullback.π (diskArrows Labels) i.val)
    (fun i ↦ WidePullback.π_arrow (diskArrows Labels) i.val)) (WidePullback.lift_base _ _ _ _)

private theorem glued_factor (a : Labels) (i : blocks a) :
    glued.left ≫ WidePullback.π (diskArrows Labels) i.val =
      disk (4, value i.val) (Prod.ext sq4 (value_sq i.val)) := by
  have h : glued ≫ Pi.lift selectBlock = good := isLimitFork.fac (Fork.ofι good compatible) .zero
  have hproj := congrArg (fun g ↦ g ≫ Pi.π pieces a) h
  simp only [Category.assoc, Pi.lift_comp_π] at hproj
  have hlocal := congrArg (fun g ↦ g.left ≫ WidePullback.π (diskArrows (blocks a)) i) hproj
  change (glued.left ≫ (selectBlock a).left) ≫ WidePullback.π (diskArrows (blocks a)) i =
    (localPoint a value value_sq).left ≫ WidePullback.π (diskArrows (blocks a)) i at hlocal
  have hsel : (selectBlock a).left ≫ WidePullback.π (diskArrows (blocks a)) i =
    WidePullback.π (diskArrows Labels) i.val := WidePullback.lift_π _ _ _ _ i
  rw [Category.assoc, hsel] at hlocal
  exact hlocal.trans (local_factor a value value_sq i)

/-- The actual equalizer lift reads the three separately supplied block coordinates. -/
example : (glued.left ≫ WidePullback.base (diskArrows Labels) ≫ ι A) PUnit.unit = 4 ∧
    (glued.left ≫ WidePullback.π (diskArrows Labels) 0 ≫ ι F) PUnit.unit = (4, 8) ∧
    (glued.left ≫ WidePullback.π (diskArrows Labels) 1 ≫ ι F) PUnit.unit = (4, 12) ∧
    (glued.left ≫ WidePullback.π (diskArrows Labels) 2 ≫ ι F) PUnit.unit = (4, 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : glued.left ≫ WidePullback.base (diskArrows Labels) = disk 4 sq4 := Over.w glued
    rw [← Category.assoc, h, disk_coord]
    rfl
  · rw [← Category.assoc, glued_factor 1 (⟨0, by decide⟩ : blocks 1), disk_coord]
    rfl
  · rw [← Category.assoc, glued_factor 2 (⟨1, by decide⟩ : blocks 2), disk_coord]
    rfl
  · rw [← Category.assoc, glued_factor 0 (⟨2, by decide⟩ : blocks 0), disk_coord]
    rfl

/-- A genuine shared-factor disagreement is detected by the ordered-pair product. -/
example : bad ≫ restrictions.1 ≠ bad ≫ restrictions.2 := by
  intro h
  let pair : Labels × Labels := (0, 2)
  let i : (blocks pair.1 ∩ blocks pair.2 : Set Labels) := ⟨1, by decide⟩
  have hcoord := congrArg (fun g ↦ (g ≫ Pi.π overlaps pair).left ≫
    WidePullback.π (diskArrows (blocks pair.1 ∩ blocks pair.2 : Set Labels)) i ≫ ι F) h
  have step0 : (0 : Labels) ≠ 2 := by decide
  simp only [diskWideSliceOverlapMaps, Category.assoc, Pi.lift_comp_π,
    Pi.lift_comp_π_assoc] at hcoord
  change ((if (0 : Labels) = 2 then localPoint 0 changed changed_sq else
      localPoint 0 value value_sq).left ≫ _ ≫ _ ≫ _) =
    ((if (2 : Labels) = 2 then localPoint 2 changed changed_sq else
      localPoint 2 value value_sq).left ≫ _ ≫ _ ≫ _) at hcoord
  rw [ite_eq_right step0, ite_eq_left (show (2 : Labels) = 2 from rfl)] at hcoord
  let from0 : (pieces 0).left ⟶ (overlaps pair).left :=
    WidePullback.lift (arrows := diskArrows (blocks 0 ∩ blocks 2 : Set Labels))
      (WidePullback.base (diskArrows (blocks 0)))
      (fun j ↦ WidePullback.π (diskArrows (blocks 0)) ⟨j.val, j.property.1⟩)
      (fun j ↦ WidePullback.π_arrow (diskArrows (blocks 0)) ⟨j.val, j.property.1⟩)
  let from2 : (pieces 2).left ⟶ (overlaps pair).left :=
    WidePullback.lift (arrows := diskArrows (blocks 0 ∩ blocks 2 : Set Labels))
      (WidePullback.base (diskArrows (blocks 2)))
      (fun j ↦ WidePullback.π (diskArrows (blocks 2)) ⟨j.val, j.property.2⟩)
      (fun j ↦ WidePullback.π_arrow (diskArrows (blocks 2)) ⟨j.val, j.property.2⟩)
  let olProj := WidePullback.π (diskArrows (blocks 0 ∩ blocks 2 : Set Labels)) i
  change (localPoint 0 value value_sq).left ≫ from0 ≫ olProj ≫ ι F =
    (localPoint 2 changed changed_sq).left ≫ from2 ≫ olProj ≫ ι F at hcoord
  have leftProjection : from0 ≫ olProj =
      WidePullback.π (diskArrows (blocks 0)) ⟨i.val, i.property.1⟩ :=
    WidePullback.lift_π _ _ _ _ i
  have rightProjection : from2 ≫ olProj =
      WidePullback.π (diskArrows (blocks 2)) ⟨i.val, i.property.2⟩ :=
    WidePullback.lift_π _ _ _ _ i
  have leftValue : (localPoint 0 value value_sq).left ≫ from0 ≫ olProj ≫ ι F =
      (↾fun _ : PUnit ↦ ((4, 12) : F)) := by
    rw [← Category.assoc from0 olProj, leftProjection, ← Category.assoc, local_factor, disk_coord]
    rfl
  have rightValue : (localPoint 2 changed changed_sq).left ≫ from2 ≫ olProj ≫ ι F =
      (↾fun _ : PUnit ↦ ((4, 8) : F)) := by
    rw [← Category.assoc from2 olProj, rightProjection, ← Category.assoc, local_factor, disk_coord]
    rfl
  exact (by decide : ((4, 12) : F) ≠ (4, 8))
    (ConcreteCategory.congr_hom (leftValue.symm.trans (hcoord.trans rightValue)) PUnit.unit)

private abbrev emptyArrows (_ : PEmpty.{1}) := projection
private abbrev emptyBlocks (a : PEmpty.{1}) : Set PEmpty.{1} := a.elim
private theorem emptyCover (i : PEmpty) : ∃ a, i ∈ emptyBlocks a := i.elim
private abbrev emptyTerminal := diskWideSliceIsTerminalOfEmpty emptyArrows emptyBlocks emptyCover
private abbrev emptyStage := Over.mk (disk (12 : A) (by decide))

/-- The actual terminal arrow for an empty cover retains a nonzero base in the slice. -/
example : ((emptyTerminal.from emptyStage).left ≫
    WidePullback.base (diskArrows PEmpty) ≫ ι A) PUnit.unit = 12 := by
  have nativeBase : (emptyTerminal.from emptyStage).left ≫
      WidePullback.base (diskArrows PEmpty) = disk (12 : A) (by decide) :=
    Over.w (emptyTerminal.from emptyStage)
  rw [← Category.assoc, nativeBase, disk_coord]
  rfl

end SquareZeroWideFactorSliceTests
