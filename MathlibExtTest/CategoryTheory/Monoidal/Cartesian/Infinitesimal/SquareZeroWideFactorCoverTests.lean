/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideFactorCover
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
# Gluing at a nonzero base modulo sixteen

The two local tuples have base four and share a factor with second coordinate twelve.
The other second coordinates are eight and four. For disjoint selections, changing
one base to eight prevents gluing even though there are no shared factor coordinates.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped AddMonObj RingObj

namespace SquareZeroWideFactorCoverTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 16
private abbrev F := A × A
private abbrev I := Fin 3

private def projection : F ⟶ A := ↾Prod.fst
private instance : IsRingHom projection where
  zero_hom := rfl
  one_hom := rfl
  add_hom := rfl
  mul_hom := rfl

private abbrev baseMaps (_ : I) := projection
private abbrev arrows {K : Type} (u : K → I) := fun j ↦ map (baseMaps (u j))
private abbrev W {K : Type} (u : K → I) :=
  widePullback (firstOrderInfinitesimals A) (fun _ : K ↦ firstOrderInfinitesimals F) (arrows u)

local notation "sel[" u "," v "]" =>
  WidePullback.lift (arrows := arrows (u ∘ v)) (WidePullback.base (arrows u))
    (fun j ↦ WidePullback.π (arrows u) (v j)) (fun j ↦ WidePullback.π_arrow (arrows u) (v j))

private def disk {U : Type} [CommRing U] (a : U) (ha : a * a = 0) :
    PUnit ⟶ firstOrderInfinitesimals U :=
  lift (↾fun _ ↦ a) (ConcreteCategory.ext_apply fun _ ↦ ha)

private theorem disk_coord {U : Type} [CommRing U] (a : U) (ha : a * a = 0) :
    disk a ha ≫ ι U = (↾fun _ ↦ a) := lift_ι _ _

private def localPoint {K : Type} (u : K → I) (b : A) (hb : b * b = 0)
    (values : K → A) (hv : ∀ j, values j * values j = 0) : PUnit ⟶ W u :=
  WidePullback.lift (arrows := arrows u) (disk b hb)
    (fun j ↦ disk (b, values j) (Prod.ext hb (hv j))) (by
      intro j
      apply firstOrderInfinitesimals.hom_ext
      simp only [arrows, Category.assoc, map_ι, reassoc_of% disk_coord, disk_coord]
      rfl)

private theorem local_base {K : Type} (u : K → I) (b : A) (hb : b * b = 0)
    (v : K → A) (hv : ∀ j, v j * v j = 0) :
    localPoint u b hb v hv ≫ WidePullback.base (arrows u) = disk b hb := by
  unfold localPoint
  rw [WidePullback.lift_base]

private theorem local_factor {K : Type} (u : K → I) (b : A) (hb : b * b = 0)
    (v : K → A) (hv : ∀ j, v j * v j = 0) (j : K) :
    localPoint u b hb v hv ≫ WidePullback.π (arrows u) j =
      disk (b, v j) (Prod.ext hb (hv j)) := by
  unfold localPoint
  rw [WidePullback.lift_π]

private abbrev L : Set I := {i | i ≠ 2}
private abbrev S : Set I := {i | i ≠ 0}
private abbrev l : L → I := Subtype.val
private abbrev r : S → I := Subtype.val
private abbrev il (i : (L ∩ S : Set I)) : L := ⟨i.val, i.property.1⟩
private abbrev ir (i : (L ∩ S : Set I)) : S := ⟨i.val, i.property.2⟩
private theorem cover : ∀ i : I, i ∈ L ∨ i ∈ S := by decide
private theorem sq4 : (4 : A) * 4 = 0 := by decide
private def lv (i : L) : A := if i.val = 0 then 8 else 12
private def rv (i : S) : A := if i.val = 1 then 12 else 4
private theorem lv_sq : ∀ i, lv i * lv i = 0 := by decide
private theorem rv_sq : ∀ i, rv i * rv i = 0 := by decide
private abbrev leftPoint := localPoint l 4 sq4 lv lv_sq
private abbrev rightPoint := localPoint r 4 sq4 rv rv_sq

private theorem agree : leftPoint ≫ sel[l, il] = rightPoint ≫ sel[r, ir] := by
  apply WidePullback.hom_ext (arrows (l ∘ il))
  · intro j
    simp only [Category.assoc, WidePullback.lift_π, local_factor]
    apply firstOrderInfinitesimals.hom_ext
    simp only [disk_coord]
    have h := (by decide : ∀ i : (L ∩ S : Set I), lv (il i) = rv (ir i)) j
    rw [h]
  · simp only [Category.assoc, WidePullback.lift_base, local_base]

private theorem pullbackSquare : IsPullback sel[id, l] sel[id, r] sel[l, il] sel[r, ir] :=
  isPullback_diskWidePullback_factorCover baseMaps L S cover

private noncomputable def glued : PUnit ⟶ W (id : I → I) :=
  pullbackSquare.lift leftPoint rightPoint agree

private theorem selectedLeft : glued ≫ sel[id, l] = leftPoint :=
  pullbackSquare.lift_fst leftPoint rightPoint agree

private theorem selectedRight : glued ≫ sel[id, r] = rightPoint :=
  pullbackSquare.lift_snd leftPoint rightPoint agree

private def readBase {K : Type} (u : K → I) (z : PUnit ⟶ W u) : A :=
  (z ≫ WidePullback.base (arrows u) ≫ ι A) PUnit.unit

private def readFactor {K : Type} (u : K → I) (z : PUnit ⟶ W u) (j : K) : F :=
  (z ≫ WidePullback.π (arrows u) j ≫ ι F) PUnit.unit

private theorem read_local_base {K : Type} (u : K → I) (b : A) (hb : b * b = 0)
    (v : K → A) (hv : ∀ j, v j * v j = 0) : readBase u (localPoint u b hb v hv) = b := by
  unfold readBase
  rw [← Category.assoc, local_base, disk_coord]
  rfl

private theorem read_local_factor {K : Type} (u : K → I) (b : A) (hb : b * b = 0)
    (v : K → A) (hv : ∀ j, v j * v j = 0) (j : K) :
    readFactor u (localPoint u b hb v hv) j = (b, v j) := by
  unfold readFactor
  rw [← Category.assoc, local_factor, disk_coord]
  rfl

private theorem read_selected_base {J K : Type} (u : K → I) (v : J → K)
    (z : PUnit ⟶ W u) : readBase (u ∘ v) (z ≫ sel[u, v]) = readBase u z := by
  unfold readBase
  simp only [Category.assoc, WidePullback.lift_base_assoc]

private theorem read_selected_factor {J K : Type} (u : K → I) (v : J → K)
    (z : PUnit ⟶ W u) (j : J) : readFactor (u ∘ v) (z ≫ sel[u, v]) j =
      readFactor u z (v j) := by
  unfold readFactor
  simp only [Category.assoc, WidePullback.lift_π_assoc]

private abbrev leftOnly : L := ⟨0, by decide⟩
private abbrev rightOnly : S := ⟨2, by decide⟩
private abbrev sharedLeft : L := ⟨1, by decide⟩
private abbrev sharedRight : S := ⟨1, by decide⟩

/-- The actual glued point has nonzero base and three unequal factor coordinates. -/
example : readBase id glued = 4 ∧ readFactor id glued 0 = (4, 8) ∧
    readFactor id glued 1 = (4, 12) ∧ readFactor id glued 2 = (4, 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← read_selected_base id l glued, selectedLeft]
    exact read_local_base l _ _ _ _
  · rw [← read_selected_factor id l glued leftOnly, selectedLeft]
    exact read_local_factor l _ _ _ _ leftOnly
  · rw [← read_selected_factor id l glued sharedLeft, selectedLeft]
    exact read_local_factor l _ _ _ _ sharedLeft
  · rw [← read_selected_factor id r glued rightOnly, selectedRight]
    exact read_local_factor r _ _ _ _ rightOnly

/-- Both selected legs have their prescribed bases and agree on the shared factor. -/
example : readBase l (glued ≫ sel[id, l]) = 4 ∧ readBase r (glued ≫ sel[id, r]) = 4 ∧
    readFactor l (glued ≫ sel[id, l]) sharedLeft = (4, 12) ∧
    readFactor r (glued ≫ sel[id, r]) sharedRight = (4, 12) := by
  rw [selectedLeft, selectedRight, read_local_base, read_local_base,
    read_local_factor, read_local_factor]
  exact ⟨rfl, rfl, rfl, rfl⟩

private abbrev DL : Set I := {i | i = 0}
private abbrev DR : Set I := {i | i ≠ 0}
private abbrev dl : DL → I := Subtype.val
private abbrev dr : DR → I := Subtype.val
private abbrev diL (i : (DL ∩ DR : Set I)) : DL := ⟨i.val, i.property.1⟩
private abbrev diR (i : (DL ∩ DR : Set I)) : DR := ⟨i.val, i.property.2⟩
private theorem sq8 : (8 : A) * 8 = 0 := by decide
private abbrev disjointLeft := localPoint dl 4 sq4 (fun _ ↦ 8) (fun _ ↦ sq8)
private abbrev disjointRight := localPoint dr 8 sq8 (fun _ ↦ 4) (fun _ ↦ sq4)

/-- A disjoint cover still has a base in its overlap. The two points cannot glue. -/
example : (∀ i : I, i ∈ DL ∨ i ∈ DR) ∧ IsEmpty (DL ∩ DR : Set I) ∧
    readBase (dl ∘ diL) (disjointLeft ≫ sel[dl, diL]) = 4 ∧
    readBase (dr ∘ diR) (disjointRight ≫ sel[dr, diR]) = 8 ∧
    ¬ (∃ z : PUnit ⟶ W (id : I → I),
      z ≫ sel[id, dl] = disjointLeft ∧ z ≫ sel[id, dr] = disjointRight) := by
  refine ⟨fun i ↦ Classical.em (i = 0), ⟨fun i ↦ i.property.2 i.property.1⟩, ?_, ?_, ?_⟩
  · exact (read_selected_base dl diL disjointLeft).trans (read_local_base dl _ _ _ _)
  · exact (read_selected_base dr diR disjointRight).trans (read_local_base dr _ _ _ _)
  · rintro ⟨z, hl, hr⟩
    have hleft : readBase id z = 4 :=
      (read_selected_base id dl z).symm.trans
        ((congrArg (readBase dl) hl).trans (read_local_base dl _ _ _ _))
    have hright : readBase id z = 8 :=
      (read_selected_base id dr z).symm.trans
        ((congrArg (readBase dr) hr).trans (read_local_base dr _ _ _ _))
    exact (by decide : (4 : A) ≠ 8) (hleft.symm.trans hright)

end SquareZeroWideFactorCoverTests
