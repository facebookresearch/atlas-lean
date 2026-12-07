/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideFactorFamilyStage
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideFactorFamily
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Ring.Prod
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
The Boolean stage swaps two nonzero base values in `ZMod 16`. A singleton block
and a full block agree at their common factor. The empty family still records
the nonconstant base.
-/

noncomputable section

open CategoryTheory Limits firstOrderInfinitesimals
open scoped RingObj AddMonObj

namespace SquareZeroWideFactorFamilyStageTest

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev A := ZMod 16
private abbrev F := A × A
private abbrev D (X : Type) [Ring X] := firstOrderInfinitesimals X
private abbrev flip : Bool ⟶ Bool := ↾Bool.not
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

private def disk {X : Type} [Ring X] (x : Bool → X) (hx : ∀ t, x t * x t = 0) : Bool ⟶ D X :=
  lift (↾x) (ConcreteCategory.hom_ext _ _ hx)
private theorem disk_coord {X : Type} [Ring X] (x : Bool → X) (hx : ∀ t, x t * x t = 0) :
    disk x hx ≫ ι X = ↾x := lift_ι _ _

private def base (t : Bool) : A := if t then 12 else 4
private theorem base_sq (t : Bool) : base t * base t = 0 := by cases t <;> decide
private abbrev basePoint := disk base base_sq

private def native {J : Type} (v : Bool → J → A) (hv : ∀ t j, v t j * v t j = 0) : Bool ⟶ W J :=
  WidePullback.lift (arrows := arrows J) basePoint
    (fun j ↦ disk (fun t ↦ (base t, v t j)) (fun t ↦ Prod.ext (base_sq t) (hv t j))) (by
      intro j
      apply firstOrderInfinitesimals.hom_ext
      simp only [arrows, Category.assoc, map_ι, reassoc_of% disk_coord, disk_coord]
      rfl)

private theorem native_base {J : Type} (v : Bool → J → A) (hv : ∀ t j, v t j * v t j = 0) :
    native v hv ≫ WidePullback.base (arrows J) = basePoint := WidePullback.lift_base _ _ _ _
private theorem native_factor {J : Type} (v : Bool → J → A) (hv : ∀ t j, v t j * v t j = 0)
    (j : J) : native v hv ≫ WidePullback.π (arrows J) j =
      disk (fun t ↦ (base t, v t j)) (fun t ↦ Prod.ext (base_sq t) (hv t j)) :=
  WidePullback.lift_π _ _ _ _ j

private def readBase {J : Type} (x : Bool ⟶ W J) (t : Bool) : A :=
  (x ≫ WidePullback.base (arrows J) ≫ ι A) t
private def readFactor {J : Type} (x : Bool ⟶ W J) (t : Bool) (j : J) : F :=
  (x ≫ WidePullback.π (arrows J) j ≫ ι F) t

private theorem read_native {J : Type} (v : Bool → J → A) (hv : ∀ t j, v t j * v t j = 0)
    (t : Bool) (j : J) : readFactor (native v hv) t j = (base t, v t j) := by
  unfold readFactor
  rw [← Category.assoc, native_factor, disk_coord]
  rfl

private theorem read_native_base {J : Type} (v : Bool → J → A)
    (hv : ∀ t j, v t j * v t j = 0) (t : Bool) : readBase (native v hv) t = base t := by
  unfold readBase
  rw [← Category.assoc, native_base, disk_coord]
  rfl

private theorem read_select {J K : Type} (u : K → J) (x : Bool ⟶ W J) (t : Bool) (j : K) :
    readFactor (x ≫ select u) t j = readFactor x t (u j) := by
  simp only [readFactor, select, Category.assoc, WidePullback.lift_π_assoc]

private abbrev blocks (a : Bool) : Set Bool := {i | a = true ∨ i = true}
private theorem cover (i : Bool) : ∃ a, i ∈ blocks a := ⟨true, Or.inl rfl⟩
private abbrev lc (a b : Bool) :=
  Set.inclusion (Set.inter_subset_left (s := blocks a) (t := blocks b))
private abbrev rc (a b : Bool) :=
  Set.inclusion (Set.inter_subset_right (s := blocks a) (t := blocks b))
private abbrev E := diskWideFactorFamilyEquiv (T := Bool) f blocks cover

private def forwardValue (t i : Bool) : A :=
  if t then (if i then 12 else 8) else (if i then 4 else 12)
private def inverseValue (t i : Bool) : A :=
  if t then (if i then 4 else 12) else (if i then 8 else 4)
private theorem forward_sq (t i : Bool) : forwardValue t i * forwardValue t i = 0 := by
  cases t <;> cases i <;> decide
private theorem inverse_sq (t i : Bool) : inverseValue t i * inverseValue t i = 0 := by
  cases t <;> cases i <;> decide
private abbrev total := native forwardValue forward_sq
private abbrev blockPoint (a : Bool) := native (fun t (i : blocks a) ↦ inverseValue t i.val)
  (fun t i ↦ inverse_sq t i.val)

private def data : DiskWideFactorFamilyData f blocks Bool where
  base := basePoint
  point := blockPoint
  overBase a := native_base _ _
  overlap a b := by
    change blockPoint a ≫ select (lc a b) = blockPoint b ≫ select (rc a b)
    apply WidePullback.hom_ext (arrows (blocks a ∩ blocks b : Set Bool))
    · intro i
      simp only [select, Category.assoc, WidePullback.lift_π, native_factor]
    · simp only [select, Category.assoc, WidePullback.lift_base, native_base]

private abbrev forwardAfter := E (flip ≫ total)
private abbrev forwardBefore := diskWideFactorFamilyPrecomp f blocks flip (E total)
private abbrev inverseAfter := E.symm (diskWideFactorFamilyPrecomp f blocks flip data)
private abbrev inverseBefore := flip ≫ E.symm data

private theorem forwardAfterRead (a : Bool) (j : blocks a) (t : Bool) :
    readFactor (forwardAfter.point a) t j = (base (!t), forwardValue (!t) j.val) := by
  change readFactor ((flip ≫ total) ≫ select (Subtype.val : blocks a → Bool)) t j = _
  rw [read_select]
  exact read_native forwardValue forward_sq (!t) j.val

private theorem forwardBeforeRead (a : Bool) (j : blocks a) (t : Bool) :
    readFactor (forwardBefore.point a) t j = (base (!t), forwardValue (!t) j.val) := by
  change readFactor (total ≫ select (Subtype.val : blocks a → Bool)) (!t) j = _
  rw [read_select]
  exact read_native forwardValue forward_sq (!t) j.val

private theorem inverseAfterRead (j t : Bool) :
    readFactor inverseAfter t j = (base (!t), inverseValue (!t) j) := by
  unfold readFactor
  change (gluePoints f blocks cover (diskWideFactorFamilyPrecomp f blocks flip data) ≫
    WidePullback.π (arrows Bool) j ≫ ι F) t = _
  unfold gluePoints
  rw [WidePullback.lift_π_assoc]
  change readFactor (blockPoint (cover j).choose) (!t) ⟨j, (cover j).choose_spec⟩ = _
  exact read_native _ _ _ _

private theorem inverseBeforeRead (j t : Bool) :
    readFactor inverseBefore t j = (base (!t), inverseValue (!t) j) := by
  change (gluePoints f blocks cover data ≫ WidePullback.π (arrows Bool) j ≫ ι F) (!t) = _
  unfold gluePoints
  rw [WidePullback.lift_π_assoc]
  change readFactor (blockPoint (cover j).choose) (!t) ⟨j, (cover j).choose_spec⟩ = _
  exact read_native _ _ _ _

private abbrev fullFalse : blocks true := ⟨false, Or.inl rfl⟩
private abbrev singletonTrue : blocks false := ⟨true, Or.inr rfl⟩

example : (ι A (forwardAfter.base false), readFactor (forwardAfter.point true) false fullFalse,
    readFactor (forwardAfter.point false) false singletonTrue) = (12, (12, 8), (12, 12)) :=
  Prod.ext (read_native_base forwardValue forward_sq true)
    (Prod.ext (forwardAfterRead true fullFalse false) (forwardAfterRead false singletonTrue false))

example : (ι A (forwardBefore.base false), readFactor (forwardBefore.point true) false fullFalse,
    readFactor (forwardBefore.point false) false singletonTrue) = (12, (12, 8), (12, 12)) :=
  Prod.ext (read_native_base forwardValue forward_sq true)
    (Prod.ext (forwardBeforeRead true fullFalse false)
      (forwardBeforeRead false singletonTrue false))

example : (readBase inverseAfter false, readFactor inverseAfter false false,
    readFactor inverseAfter false true) = (12, (12, 12), (12, 4)) := by
  refine Prod.ext ?_ (Prod.ext (inverseAfterRead false false) (inverseAfterRead true false))
  unfold readBase
  change (gluePoints f blocks cover (diskWideFactorFamilyPrecomp f blocks flip data) ≫
    WidePullback.base (arrows Bool) ≫ ι A) false = 12
  unfold gluePoints
  rw [WidePullback.lift_base_assoc]
  exact ConcreteCategory.congr_hom (disk_coord _ base_sq) true

example : (readBase inverseBefore false, readFactor inverseBefore false false,
    readFactor inverseBefore false true) = (12, (12, 12), (12, 4)) := by
  refine Prod.ext ?_ (Prod.ext (inverseBeforeRead false false) (inverseBeforeRead true false))
  change (gluePoints f blocks cover data ≫ WidePullback.base (arrows Bool) ≫ ι A) true = 12
  unfold gluePoints
  rw [WidePullback.lift_base_assoc]
  exact ConcreteCategory.congr_hom (disk_coord _ base_sq) true

private abbrev noBlocks (a : Empty) : Set Empty := a.elim
private abbrev noCover (i : Empty) : ∃ a, i ∈ noBlocks a := i.elim
private abbrev emptyE := diskWideFactorFamilyEquiv (T := Bool) f noBlocks noCover
private abbrev emptySource : Bool ⟶ W Empty := native (fun _ i ↦ i.elim) (fun _ i ↦ i.elim)
private def emptyData : DiskWideFactorFamilyData f noBlocks Bool where
  base := basePoint
  point a := a.elim
  overBase a := a.elim
  overlap a := a.elim

example : (ι A ((emptyE (flip ≫ emptySource)).base false),
    ι A ((emptyE (flip ≫ emptySource)).base true)) = (12, 4) :=
  Prod.ext (read_native_base _ _ true) (read_native_base _ _ false)

example : (ι A ((diskWideFactorFamilyPrecomp f noBlocks flip (emptyE emptySource)).base false),
    ι A ((diskWideFactorFamilyPrecomp f noBlocks flip (emptyE emptySource)).base true)) = (12, 4) :=
  Prod.ext (read_native_base _ _ true) (read_native_base _ _ false)

private abbrev emptyAfter := emptyE.symm (diskWideFactorFamilyPrecomp f noBlocks flip emptyData)
private abbrev emptyBefore := flip ≫ emptyE.symm emptyData

private theorem emptyAfterRead (t : Bool) : readBase emptyAfter t = base (!t) := by
  change (gluePoints f noBlocks noCover (diskWideFactorFamilyPrecomp f noBlocks flip emptyData) ≫
    WidePullback.base (arrows Empty) ≫ ι A) t = _
  unfold gluePoints
  rw [WidePullback.lift_base_assoc]
  exact ConcreteCategory.congr_hom (disk_coord _ base_sq) (!t)

private theorem emptyBeforeRead (t : Bool) : readBase emptyBefore t = base (!t) := by
  change (gluePoints f noBlocks noCover emptyData ≫ WidePullback.base (arrows Empty) ≫ ι A)
    (!t) = _
  unfold gluePoints
  rw [WidePullback.lift_base_assoc]
  exact ConcreteCategory.congr_hom (disk_coord _ base_sq) (!t)

example : (readBase emptyAfter false, readBase emptyAfter true) = (12, 4) :=
  Prod.ext (emptyAfterRead false) (emptyAfterRead true)

example : (readBase emptyBefore false, readBase emptyBefore true) = (12, 4) :=
  Prod.ext (emptyBeforeRead false) (emptyBeforeRead true)

end SquareZeroWideFactorFamilyStageTest
