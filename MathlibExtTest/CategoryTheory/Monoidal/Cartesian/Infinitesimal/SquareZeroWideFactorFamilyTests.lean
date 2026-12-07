/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideFactorFamily
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
# Three overlapping square-zero disk blocks

The three blocks omit different labels. They share base four modulo sixteen,
with second factor coordinates eight, twelve and four. Changing a shared
coordinate without changing the base prevents descent.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped AddMonObj RingObj

namespace SquareZeroWideFactorFamilyTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 16
private abbrev F := A × A
private abbrev I := Fin 3
private abbrev D (U : Type) [CommRing U] := firstOrderInfinitesimals (C := Type) U
private def proj : F ⟶ A := ↾Prod.fst
private instance : IsRingHom proj where
  zero_hom := rfl
  one_hom := rfl
  add_hom := rfl
  mul_hom := rfl

private abbrev f (_ : I) := proj
private abbrev blocks (a : I) : Set I := {i | i ≠ a}
private theorem cover : ∀ i : I, ∃ a : I, i ∈ blocks a := by decide

private abbrev arrows {J : Type} (_ : J → I) := fun _ : J ↦ map proj
private abbrev W {J : Type} (u : J → I) :=
  widePullback (D A) (fun _ : J ↦ D F) (arrows u)
private abbrev block (a : I) : blocks a → I := Subtype.val
private abbrev inter (a b : I) : (blocks a ∩ blocks b : Set I) → I := Subtype.val
private abbrev lc (a b : I) :=
  Set.inclusion (Set.inter_subset_left (s := blocks a) (t := blocks b))
private abbrev rc (a b : I) :=
  Set.inclusion (Set.inter_subset_right (s := blocks a) (t := blocks b))

private abbrev select {J K : Type} (u : J → I) (v : K → J) : W u ⟶ W (u ∘ v) :=
  WidePullback.lift (arrows := arrows (u ∘ v)) (WidePullback.base (arrows u))
    (fun j ↦ WidePullback.π (arrows u) (v j)) (fun j ↦ WidePullback.π_arrow (arrows u) (v j))

private def disk {U : Type} [CommRing U] (a : U) (ha : a * a = 0) : PUnit ⟶ D U :=
  lift (↾fun _ ↦ a) (ConcreteCategory.ext_apply fun _ ↦ ha)

private theorem disk_coord {U : Type} [CommRing U] (a : U) (ha : a * a = 0) :
    disk a ha ≫ ι U = (↾fun _ ↦ a) := lift_ι _ _

private theorem sq4 : (4 : A) * 4 = 0 := by decide
private def value (i : I) : A := ![8, 12, 4] i
private theorem value_sq : ∀ i, value i * value i = 0 := by decide
private def badValue (i : I) : A := if i = 1 then 8 else value i
private theorem badValue_sq : ∀ i, badValue i * badValue i = 0 := by decide

private def native {J : Type} (u : J → I) (v : J → A)
    (hv : ∀ j, v j * v j = 0) : PUnit ⟶ W u :=
  WidePullback.lift (arrows := arrows u) (disk 4 sq4)
    (fun j ↦ disk (4, v j) (Prod.ext sq4 (hv j))) (by
      intro j
      apply firstOrderInfinitesimals.hom_ext
      simp only [arrows, Category.assoc, map_ι, reassoc_of% disk_coord, disk_coord]
      rfl)

private abbrev localPoint (a : I) := native (block a) (value ∘ block a) (fun j ↦ value_sq j.val)
private abbrev total := native (id : I → I) value value_sq

private theorem native_base {J : Type} (u : J → I) (v : J → A)
    (hv : ∀ j, v j * v j = 0) : native u v hv ≫ WidePullback.base (arrows u) = disk 4 sq4 :=
  WidePullback.lift_base _ _ _ _

private theorem native_factor {J : Type} (u : J → I) (v : J → A)
    (hv : ∀ j, v j * v j = 0) (j : J) : native u v hv ≫ WidePullback.π (arrows u) j =
      disk (4, v j) (Prod.ext sq4 (hv j)) := WidePullback.lift_π _ _ _ _ j

private def data : DiskWideFactorFamilyData f blocks PUnit where
  base := disk 4 sq4
  point := localPoint
  overBase a := native_base (block a) _ _
  overlap a b := by
    change localPoint a ≫ select (block a) (lc a b) = localPoint b ≫ select (block b) (rc a b)
    apply WidePullback.hom_ext (arrows (inter a b))
    · intro j
      simp only [select, Category.assoc, WidePullback.lift_π, native_factor]
      rfl
    · simp only [select, Category.assoc, WidePullback.lift_base, native_base]

private abbrev E := diskWideFactorFamilyEquiv (T := PUnit) f blocks cover
private abbrev glued := E.symm data

private def read {J : Type} (u : J → I) (z : PUnit ⟶ W u) (j : J) : F :=
  (z ≫ WidePullback.π (arrows u) j ≫ ι F) PUnit.unit

private theorem read_native {J : Type} (u : J → I) (v : J → A)
    (hv : ∀ j, v j * v j = 0) (j : J) : read u (native u v hv) j = (4, v j) := by
  unfold read
  rw [← Category.assoc, native_factor, disk_coord]
  rfl

private theorem read_selected {J K : Type} (u : J → I) (v : K → J)
    (z : PUnit ⟶ W u) (i : K) : read (u ∘ v) (z ≫ select u v) i = read u z (v i) := by
  simp only [read, select, Category.assoc, WidePullback.lift_π_assoc]

/-- Three actual forward restrictions of the full point retain different factors. -/
example : read (block 0) (E total |>.point 0) ⟨1, by decide⟩ = (4, 12) ∧
    read (block 1) (E total |>.point 1) ⟨2, by decide⟩ = (4, 4) ∧
    read (block 2) (E total |>.point 2) ⟨0, by decide⟩ = (4, 8) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    change read _ (total ≫ select id _) _ = _
    rw [read_selected, read_native]
    rfl

/-- Compute the actual inverse from its native lift and the separately supplied block legs. -/
example : read id glued 0 = (4, 8) ∧ read id glued 1 = (4, 12) ∧
    read id glued 2 = (4, 4) ∧ (glued ≫ WidePullback.base (arrows id) ≫ ι A) PUnit.unit = 4 := by
  have h (i : I) : read id glued i = (4, value i) := by
    unfold read
    change (gluePoints f blocks cover data ≫ WidePullback.π (arrows id) i ≫ ι F) PUnit.unit = _
    unfold gluePoints
    rw [WidePullback.lift_π_assoc]
    change read (block (cover i).choose) (localPoint (cover i).choose)
      ⟨i, (cover i).choose_spec⟩ = _
    exact read_native _ _ _ _
  refine ⟨h 0, h 1, h 2, ?_⟩
  change (gluePoints f blocks cover data ≫ WidePullback.base (arrows id) ≫ ι A) PUnit.unit = 4
  unfold gluePoints
  rw [WidePullback.lift_base_assoc]
  exact ConcreteCategory.congr_hom (disk_coord (4 : A) sq4) PUnit.unit

private abbrev conflicting := native (block 2) (badValue ∘ block 2) (fun j ↦ badValue_sq j.val)

/-- Equal bases do not repair a mismatch on a shared factor. -/
example : localPoint 0 ≫ WidePullback.base (arrows (block 0)) =
    conflicting ≫ WidePullback.base (arrows (block 2)) ∧
    localPoint 0 ≫ select (block 0) (lc 0 2) ≠ conflicting ≫ select (block 2) (rc 0 2) := by
  refine ⟨(native_base _ _ _).trans (native_base _ _ _).symm, ?_⟩
  intro h
  let i : (blocks 0 ∩ blocks 2 : Set I) := ⟨1, by decide⟩
  have hh := congrArg (fun z ↦ read (inter 0 2) z i) h
  change read (block 0 ∘ lc 0 2) (localPoint 0 ≫ select (block 0) (lc 0 2)) i =
    read (block 2 ∘ rc 0 2) (conflicting ≫ select (block 2) (rc 0 2)) i at hh
  rw [read_selected, read_selected, read_native, read_native] at hh
  exact (by decide : ((4, 12) : F) ≠ (4, 8)) hh

private abbrev nilBlocks (a : PEmpty) : Set PEmpty := a.elim
private abbrev nilF (_ : PEmpty) := proj
private abbrev nilCover (i : PEmpty) : ∃ a : PEmpty, i ∈ nilBlocks a := i.elim
private abbrev nilE := diskWideFactorFamilyEquiv (T := PUnit) nilF nilBlocks nilCover
private def nilPoint : PUnit ⟶ widePullback (D A) (fun _ : PEmpty ↦ D F) (fun _ ↦ map proj) :=
  WidePullback.lift (arrows := fun _ : PEmpty ↦ map proj) (disk 12 (by decide))
    (fun i ↦ i.elim) (fun i ↦ i.elim)
private def nilData : DiskWideFactorFamilyData nilF nilBlocks PUnit where
  base := disk 8 (by decide)
  point a := a.elim
  overBase a := a.elim
  overlap a := a.elim

/-- Empty blocks retain the base in both directions, with independently supplied values. -/
example : ((nilE nilPoint).base ≫ ι A) PUnit.unit = 12 ∧
    (nilE.symm nilData ≫ WidePullback.base (fun _ : PEmpty ↦ map proj) ≫ ι A) PUnit.unit = 8 := by
  constructor
  · change (nilPoint ≫ WidePullback.base (fun _ : PEmpty ↦ map proj) ≫ ι A) PUnit.unit = 12
    unfold nilPoint
    rw [WidePullback.lift_base_assoc, disk_coord]
    rfl
  · change (gluePoints nilF nilBlocks nilCover nilData ≫
      WidePullback.base (fun _ : PEmpty ↦ map proj) ≫ ι A) PUnit.unit = 8
    unfold gluePoints
    rw [WidePullback.lift_base_assoc]
    exact ConcreteCategory.congr_hom (disk_coord (8 : A) (by decide)) PUnit.unit

end SquareZeroWideFactorFamilyTests
