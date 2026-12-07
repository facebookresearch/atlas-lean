/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroSparseComponentChoices
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideFactorFamilyTests
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
The sole selected edge joins blocks zero and one. Both prescribe `(4,12)` at label zero,
while the isolated block two prescribes `(4,8)` at the same label. The base is `4` modulo `16`.
-/

noncomputable section

open CategoryTheory Limits firstOrderInfinitesimals
open scoped RingObj

namespace SquareZeroSparseComponentChoicesTest

open SquareZeroWideFactorFamilyTests (A F I D proj f arrows W select disk disk_coord sq4
  native native_base native_factor read_native)

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev blocks (_ : I) : Set I := Set.univ
private def edges (a b : I) : Prop := a = 0 ∧ b = 1
private abbrev block (a : I) : blocks a → I := Subtype.val
private abbrev inter (a b : I) : (blocks a ∩ blocks b : Set I) → I := Subtype.val
private abbrev left (a b : I) :=
  Set.inclusion (Set.inter_subset_left (s := blocks a) (t := blocks b))
private abbrev right (a b : I) :=
  Set.inclusion (Set.inter_subset_right (s := blocks a) (t := blocks b))
private theorem overlap (a b : I) (_ : edges a b) :
    HasWidePullback (D A) (fun _ : (blocks a ∩ blocks b : Set I) ↦ D F) (arrows (inter a b)) :=
  inferInstance

private abbrev Occ (i : I) := {a : I // i ∈ blocks a}
private abbrev Cmp (i : I) := Relation.EqvGen.setoid (fun a b : Occ i ↦ edges a.val b.val)
private abbrev cls (i a : I) : Quotient (Cmp i) := Quotient.mk _ ⟨a, trivial⟩

example : cls 0 0 = cls 0 1 := Quotient.sound (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩)

private theorem mark (i : I) {a b : Occ i} (h : (Cmp i).r a b) : (a.val = 2) ↔ (b.val = 2) := by
  change Relation.EqvGen _ a b at h
  induction h with
  | rel a b he =>
    rw [he.1, he.2]
    decide
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

example : cls 0 0 ≠ cls 0 2 := fun h ↦
  (by decide : (0 : I) ≠ 2) ((mark 0 (Quotient.exact h)).mpr rfl)

private def coordinate (a : I) : A := if a = 2 then 8 else 12
private theorem sq (a : I) : coordinate a * coordinate a = 0 := by
  unfold coordinate
  split <;> decide
private abbrev point (a : I) := native (block a) (fun _ ↦ coordinate a) (fun _ ↦ sq a)
private theorem overBase (a : I) :
    point a ≫ WidePullback.base (arrows (block a)) = disk 4 sq4 := native_base _ _ _

private theorem agree (a b : I) (e : edges a b) :
    letI := overlap a b e
    point a ≫ select (block a) (left a b) = point b ≫ select (block b) (right a b) := by
  obtain ⟨rfl, rfl⟩ := e
  let := overlap 0 1 ⟨rfl, rfl⟩
  apply WidePullback.hom_ext (arrows (inter 0 1))
  · intro j
    simp only [select, Category.assoc, WidePullback.lift_π, native_factor]
    rfl
  · simp only [select, Category.assoc, WidePullback.lift_base, native_base]

private abbrev e := diskWideComponentChoicesEquiv f blocks edges overlap (disk 4 sq4)
private abbrev family := (⟨point, overBase, agree⟩ :
  {p : (∀ a : I, PUnit ⟶ W (block a)) //
    (∀ a, p a ≫ WidePullback.base (arrows (block a)) = disk 4 sq4) ∧
    ∀ a b (h : edges a b),
      letI := overlap a b h
      p a ≫ select (block a) (left a b) = p b ≫ select (block b) (right a b)})

private theorem directRead (a : I) :
    (((e family 0 (cls 0 a)).val ≫ ι F) PUnit.unit) = (4, coordinate a) := by
  change SquareZeroWideFactorFamilyTests.read (block a) (point a) ⟨0, trivial⟩ = _
  exact read_native _ _ _ _

example : ((e family 0 (cls 0 0)).val ≫ ι F) PUnit.unit = (4, 12) ∧
    ((e family 0 (cls 0 1)).val ≫ ι F) PUnit.unit = (4, 12) ∧
    ((e family 0 (cls 0 2)).val ≫ ι F) PUnit.unit = (4, 8) :=
  ⟨directRead 0, directRead 1, directRead 2⟩

private def diskValue (a : I) : {p : PUnit ⟶ D F // p ≫ map proj = disk 4 sq4} := by
  refine ⟨disk (4, coordinate a) (Prod.ext sq4 (sq a)), ?_⟩
  apply firstOrderInfinitesimals.hom_ext
  simp only [Category.assoc, map_ι, reassoc_of% disk_coord, disk_coord]
  rfl

private def choices (i : I) : Quotient (Cmp i) → {p : PUnit ⟶ D F // p ≫ map proj = disk 4 sq4} :=
  Quotient.lift (fun a : Occ i ↦ diskValue a.val) (by
    intro a b h
    have hm := mark i h
    apply Subtype.ext
    apply firstOrderInfinitesimals.hom_ext
    change disk ((4, coordinate a.val) : F) (Prod.ext sq4 (sq a.val)) ≫ ι F =
      disk ((4, coordinate b.val) : F) (Prod.ext sq4 (sq b.val)) ≫ ι F
    rw [disk_coord, disk_coord]
    simp only [coordinate, hm])

private theorem inverseRead (a : I) :
    (((e.symm choices).val a ≫ WidePullback.π (arrows (block a)) ⟨0, trivial⟩ ≫ ι F)
      PUnit.unit) = (4, coordinate a) := by
  change ((WidePullback.lift (arrows := arrows (block a)) (disk 4 sq4)
    (fun j ↦ (choices j.val (cls j.val a)).val)
    (fun j ↦ (choices j.val (cls j.val a)).property) ≫
      WidePullback.π (arrows (block a)) ⟨0, trivial⟩ ≫ ι F) PUnit.unit) = _
  rw [WidePullback.lift_π_assoc]
  exact ConcreteCategory.congr_hom (disk_coord ((4, coordinate a) : F)
    (Prod.ext sq4 (sq a))) PUnit.unit

example : (((e.symm choices).val 0 ≫ WidePullback.π (arrows (block 0)) ⟨0, trivial⟩ ≫ ι F)
      PUnit.unit) = (4, 12) ∧
    (((e.symm choices).val 1 ≫ WidePullback.π (arrows (block 1)) ⟨0, trivial⟩ ≫ ι F)
      PUnit.unit) = (4, 12) ∧
    (((e.symm choices).val 2 ≫ WidePullback.π (arrows (block 2)) ⟨0, trivial⟩ ≫ ι F)
      PUnit.unit) = (4, 8) := ⟨inverseRead 0, inverseRead 1, inverseRead 2⟩

example : ¬ ∃ x : PUnit ⟶ W (id : I → I),
    x ≫ WidePullback.base (arrows id) = disk 4 sq4 ∧
      ∀ a, x ≫ select id (block a) = point a := by
  intro h
  have same := (diskWideComponentChoices_glues_iff f blocks edges overlap (disk 4 sq4)
    (fun _ ↦ ⟨0, trivial⟩) family).mp h 0 (cls 0 0) (cls 0 2)
  have hread := congrArg (fun p ↦ (p.val ≫ ι F) PUnit.unit) same
  exact (by decide : ((4, 12) : F) ≠ (4, 8)) ((directRead 0).symm.trans
    (hread.trans (directRead 2)))

example : ¬ ∃ x : PUnit ⟶ W (id : I → I),
    ∀ a, x ≫ select id (block a) = point a := by
  rintro ⟨x, hx⟩
  have readBlock (a : I) : SquareZeroWideFactorFamilyTests.read id x 0 = (4, coordinate a) := by
    let j : blocks a := ⟨0, trivial⟩
    have h := congrArg (fun p ↦ SquareZeroWideFactorFamilyTests.read (block a) p j) (hx a)
    exact (SquareZeroWideFactorFamilyTests.read_selected id (block a) x j).symm.trans
      (h.trans (read_native _ _ _ _))
  exact (by decide : ((4, 12) : F) ≠ (4, 8)) ((readBlock 0).symm.trans (readBlock 2))

private def constantChoices (i : I) :
    Quotient (Cmp i) → {p : PUnit ⟶ D F // p ≫ map proj = disk 4 sq4} :=
  fun _ ↦ diskValue 2

private abbrev constantFamily := e.symm constantChoices
private abbrev cover (i : I) : ∃ a, i ∈ blocks a := ⟨0, trivial⟩

example : ∃ x : PUnit ⟶ W (id : I → I),
    x ≫ WidePullback.base (arrows id) = disk 4 sq4 ∧
      ∀ a, x ≫ select id (block a) = constantFamily.val a := by
  apply (diskWideComponentChoices_glues_iff f blocks edges overlap (disk 4 sq4)
    cover constantFamily).mpr
  intro i c d
  rw [e.apply_symm_apply]
  rfl

private def constantFullPoint : PUnit ⟶ W (id : I → I) :=
  WidePullback.lift (arrows := arrows id) (disk 4 sq4)
    (fun i ↦ (constantChoices i (cls i 0)).val)
    (fun i ↦ (constantChoices i (cls i 0)).property)

example (a : I) : constantFullPoint ≫ select id (block a) = constantFamily.val a := by
  change constantFullPoint ≫ select id (block a) =
    WidePullback.lift (arrows := arrows (block a)) (disk 4 sq4)
      (fun j ↦ (constantChoices j.val (cls j.val a)).val)
      (fun j ↦ (constantChoices j.val (cls j.val a)).property)
  apply WidePullback.hom_ext (arrows (block a))
  · intro j
    simp only [select, Category.assoc, WidePullback.lift_π, constantFullPoint, constantChoices]
  · simp only [select, Category.assoc, WidePullback.lift_base, constantFullPoint]

example : (constantFullPoint ≫ WidePullback.base (arrows id) ≫ ι A) PUnit.unit = 4 ∧
    (constantFullPoint ≫ WidePullback.π (arrows id) 0 ≫ ι F) PUnit.unit = (4, 8) := by
  constructor
  · unfold constantFullPoint
    rw [WidePullback.lift_base_assoc]
    exact ConcreteCategory.congr_hom (disk_coord (4 : A) sq4) PUnit.unit
  · unfold constantFullPoint
    rw [WidePullback.lift_π_assoc]
    change (disk ((4, coordinate 2) : F) (Prod.ext sq4 (sq 2)) ≫ ι F) PUnit.unit = _
    exact ConcreteCategory.congr_hom (disk_coord ((4, coordinate 2) : F)
      (Prod.ext sq4 (sq 2))) PUnit.unit

end SquareZeroSparseComponentChoicesTest
