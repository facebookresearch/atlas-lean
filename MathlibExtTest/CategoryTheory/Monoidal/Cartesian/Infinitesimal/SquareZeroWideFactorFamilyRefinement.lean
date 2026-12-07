/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideFactorFamilyRefinement
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideFactorFamily
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Ring.Prod
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
The original two blocks cover three factors and meet at the middle factor.
Refinement has four singleton blocks, two of which select that middle factor
from different parents. Both gluings retain the common base and the three
factor values.
-/

noncomputable section

open CategoryTheory Limits firstOrderInfinitesimals
open scoped RingObj AddMonObj

namespace SquareZeroWideFactorFamilyRefinementTest

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev A := ZMod 16
private abbrev F := A × A
private abbrev D (X : Type) [Ring X] := firstOrderInfinitesimals X
private def proj : F ⟶ A := ↾Prod.fst
private instance : IsRingHom proj where
  zero_hom := rfl
  one_hom := rfl
  add_hom := rfl
  mul_hom := rfl

private abbrev f {J : Type} (_ : J) := proj
private abbrev arrows (J : Type) := fun _ : J ↦ map proj
private abbrev W (J : Type) := widePullback (D A) (fun _ : J ↦ D F) (arrows J)
private abbrev select {J K : Type} (u : K → J) : W J ⟶ W K :=
  WidePullback.lift (arrows := arrows K) (WidePullback.base (arrows J))
    (fun k ↦ WidePullback.π (arrows J) (u k)) (fun k ↦ WidePullback.π_arrow (arrows J) (u k))

private def disk {X : Type} [Ring X] (x : X) (hx : x * x = 0) : PUnit ⟶ D X :=
  lift (↾fun _ ↦ x) (ConcreteCategory.hom_ext _ _ fun _ ↦ hx)
private theorem disk_coord {X : Type} [Ring X] (x : X) (hx : x * x = 0) :
    disk x hx ≫ ι X = ↾fun _ ↦ x := lift_ι _ _
private theorem sq4 : (4 : A) * 4 = 0 := by decide
private abbrev base := disk (4 : A) sq4
private def native {J : Type} (v : J → A) (hv : ∀ j, v j * v j = 0) : PUnit ⟶ W J :=
  WidePullback.lift (arrows := arrows J) base
    (fun j ↦ disk (4, v j) (Prod.ext sq4 (hv j))) (by
      intro j
      apply firstOrderInfinitesimals.hom_ext
      simp only [arrows, Category.assoc, map_ι, reassoc_of% disk_coord, disk_coord]
      rfl)
private theorem native_base {J : Type} (v : J → A) (hv : ∀ j, v j * v j = 0) :
    native v hv ≫ WidePullback.base (arrows J) = base := WidePullback.lift_base _ _ _ _
private theorem native_factor {J : Type} (v : J → A) (hv : ∀ j, v j * v j = 0) (j : J) :
    native v hv ≫ WidePullback.π (arrows J) j = disk (4, v j) (Prod.ext sq4 (hv j)) :=
  WidePullback.lift_π _ _ _ _ j
private def read {J : Type} (x : PUnit ⟶ W J) (j : J) : F :=
  (x ≫ WidePullback.π (arrows J) j ≫ ι F) PUnit.unit
private def readBase {J : Type} (x : PUnit ⟶ W J) : A :=
  (x ≫ WidePullback.base (arrows J) ≫ ι A) PUnit.unit
private theorem read_native {J : Type} (v : J → A) (hv : ∀ j, v j * v j = 0) (j : J) :
    read (native v hv) j = (4, v j) := by
  unfold read
  rw [← Category.assoc, native_factor, disk_coord]
  rfl
private theorem read_select {J K : Type} (u : K → J) (x : PUnit ⟶ W J) (j : K) :
    read (x ≫ select u) j = read x (u j) := by
  simp only [read, select, Category.assoc, WidePullback.lift_π_assoc]

private abbrev I := Fin 3
private abbrev L := Fin 4
private abbrev blocks (a : Bool) : Set I := {i | i ≠ if a then 2 else 0}
private theorem cover : ∀ i, ∃ a, i ∈ blocks a := by decide
private def value (i : I) : A := ![8, 12, 4] i
private theorem value_sq : ∀ i, value i * value i = 0 := by decide
private abbrev blockPoint (a : Bool) := native (fun i : blocks a ↦ value i.val)
  (fun i ↦ value_sq i.val)
private abbrev lc (a b : Bool) :=
  Set.inclusion (Set.inter_subset_left (s := blocks a) (t := blocks b))
private abbrev rc (a b : Bool) :=
  Set.inclusion (Set.inter_subset_right (s := blocks a) (t := blocks b))

private def oldData : DiskWideFactorFamilyData f blocks PUnit where
  base := base
  point := blockPoint
  overBase _ := native_base _ _
  overlap a b := by
    change blockPoint a ≫ select (lc a b) = blockPoint b ≫ select (rc a b)
    apply WidePullback.hom_ext (arrows (blocks a ∩ blocks b : Set I))
    · intro j
      simp only [select, Category.assoc, WidePullback.lift_π, native_factor]
    · simp only [select, Category.assoc, WidePullback.lift_base, native_base]

private def label (l : L) : I := ![2, 1, 1, 0] l
private def parent (l : L) : Bool := l.val ≥ 2
private abbrev refined (l : L) : Set I := {i | i = label l}
private theorem included (l : L) : refined l ⊆ blocks (parent l) := by
  intro i hi
  change i = label l at hi
  subst i
  fin_cases l <;> decide
private theorem refinedCover : ∀ i, ∃ l, i ∈ refined l := by decide
private abbrev newData := diskWideFactorFamilyRefine f blocks refined parent included oldData

private theorem read_refined (l : L) (i : refined l) :
    read (newData.point l) i = (4, value i.val) := by
  change read (blockPoint (parent l) ≫ select (Set.inclusion (included l))) i = _
  rw [read_select]
  exact read_native _ _ _

example :
    (read (newData.point 0) ⟨2, rfl⟩, read (newData.point 1) ⟨1, rfl⟩,
      read (newData.point 2) ⟨1, rfl⟩, read (newData.point 3) ⟨0, rfl⟩) =
        ((4, 4), (4, 12), (4, 12), (4, 8)) := by
  simp only [read_refined]
  rfl

example : parent 1 ≠ parent 2 := by decide

private abbrev oldGlue := (diskWideFactorFamilyEquiv f blocks cover).symm oldData
private abbrev newGlue := (diskWideFactorFamilyEquiv f refined refinedCover).symm newData

-- Compute the actual original inverse by its lift projections, without the refinement law.
private theorem read_old (i : I) : read oldGlue i = (4, value i) := by
  change (gluePoints f blocks cover oldData ≫ WidePullback.π (arrows I) i ≫ ι F) PUnit.unit = _
  unfold gluePoints
  rw [WidePullback.lift_π_assoc]
  change read (blockPoint (cover i).choose) ⟨i, (cover i).choose_spec⟩ = _
  exact read_native _ _ _

private theorem read_new (i : I) : read newGlue i = (4, value i) := by
  change (gluePoints f refined refinedCover newData ≫ WidePullback.π (arrows I) i ≫ ι F)
    PUnit.unit = _
  unfold gluePoints
  rw [WidePullback.lift_π_assoc]
  exact read_refined (refinedCover i).choose ⟨i, (refinedCover i).choose_spec⟩

example : (read oldGlue 0, read oldGlue 1, read oldGlue 2, readBase oldGlue) =
    ((4, 8), (4, 12), (4, 4), 4) := by
  simp only [read_old, readBase]
  change (_, _, _, (gluePoints f blocks cover oldData ≫ WidePullback.base (arrows I) ≫ ι A)
    PUnit.unit) = _
  unfold gluePoints
  rw [WidePullback.lift_base_assoc]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (ConcreteCategory.congr_hom (disk_coord _ sq4) _)))

example : (read newGlue 0, read newGlue 1, read newGlue 2, readBase newGlue) =
    ((4, 8), (4, 12), (4, 4), 4) := by
  simp only [read_new, readBase]
  change (_, _, _, (gluePoints f refined refinedCover newData ≫
    WidePullback.base (arrows I) ≫ ι A) PUnit.unit) = _
  unfold gluePoints
  rw [WidePullback.lift_base_assoc]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (ConcreteCategory.congr_hom (disk_coord _ sq4) _)))

private abbrev noBlocks (a : Empty) : Set Empty := a.elim
private abbrev noCover (i : Empty) : ∃ a, i ∈ noBlocks a := i.elim
private def emptyData : DiskWideFactorFamilyData f noBlocks PUnit where
  base := disk (12 : A) (by decide)
  point a := a.elim
  overBase a := a.elim
  overlap a := a.elim
private abbrev emptyRefined :=
  diskWideFactorFamilyRefine f noBlocks noBlocks id (fun a ↦ a.elim) emptyData
private abbrev emptyEquiv := diskWideFactorFamilyEquiv (T := PUnit) f noBlocks noCover

example : readBase (emptyEquiv.symm emptyData) = 12 := by
  change (gluePoints f noBlocks noCover emptyData ≫ WidePullback.base (arrows Empty) ≫ ι A)
    PUnit.unit = _
  unfold gluePoints
  rw [WidePullback.lift_base_assoc]
  exact ConcreteCategory.congr_hom (disk_coord (12 : A) (by decide)) PUnit.unit

example : readBase (emptyEquiv.symm emptyRefined) = 12 := by
  change (gluePoints f noBlocks noCover emptyRefined ≫ WidePullback.base (arrows Empty) ≫ ι A)
    PUnit.unit = _
  unfold gluePoints
  rw [WidePullback.lift_base_assoc]
  exact ConcreteCategory.congr_hom (disk_coord (12 : A) (by decide)) PUnit.unit

end SquareZeroWideFactorFamilyRefinementTest
