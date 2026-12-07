/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideSparseExtension
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideFactorFamilyTests
import Mathlib.Tactic.FinCases

/-!
Three blocks contain factor `0` and only block `0` contains factor `1`.
The edges `0 → 1 → 2` carry overlap data, but `0 → 2` is not an edge.
The omitted factor `2` has two different disk lifts of the base element `4`.
-/

noncomputable section

open CategoryTheory Limits firstOrderInfinitesimals
open scoped RingObj AddMonObj

namespace SquareZeroWideSparseExtensionTests

open SquareZeroWideFactorFamilyTests (A F I D proj f arrows W select disk disk_coord sq4
  native native_base native_factor read read_native)

attribute [local instance] PointwiseRingTest.typeCommRingObj

private def blocks (a : I) : Set I := {i | i = 0 ∨ (a = 0 ∧ i = 1)}
private def edges (a b : I) : Prop := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
private def value (i : I) : A := ![12, 8, 4] i
private theorem sq (i : I) : value i * value i = 0 := by fin_cases i <;> decide
private abbrev block (a : I) : blocks a → I := Subtype.val
private abbrev inter (a b : I) : (blocks a ∩ blocks b : Set I) → I := Subtype.val
private abbrev left (a b : I) :=
  Set.inclusion (Set.inter_subset_left (s := blocks a) (t := blocks b))
private abbrev right (a b : I) :=
  Set.inclusion (Set.inter_subset_right (s := blocks a) (t := blocks b))

private theorem overlap (a b : I) (_ : edges a b) :
    HasWidePullback (D A) (fun _ : (blocks a ∩ blocks b : Set I) ↦ D F) (arrows (inter a b)) :=
  inferInstance

example : edges 0 1 ∧ edges 1 2 ∧ ¬ edges 0 2 ∧ (0 : I) ∈ blocks 0 ∩ blocks 2 := by
  exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, by unfold edges; decide, Or.inl rfl, Or.inl rfl⟩

private abbrev middle : {a : I // (0 : I) ∈ blocks a} := ⟨1, Or.inl rfl⟩
private theorem toCenter (a : {a : I // (0 : I) ∈ blocks a}) :
    Relation.EqvGen (fun a b : {a : I // (0 : I) ∈ blocks a} ↦ edges a.val b.val) a middle := by
  rcases a with ⟨a, ha⟩
  fin_cases a
  · exact .rel _ _ (Or.inl ⟨rfl, rfl⟩)
  · exact .refl _
  · exact .symm _ _ (.rel _ _ (Or.inr ⟨rfl, rfl⟩))

private theorem connected (i : I) (a b : {a : I // i ∈ blocks a}) :
    Relation.EqvGen (fun a b : {a : I // i ∈ blocks a} ↦ edges a.val b.val) a b := by
  by_cases h : i = 0
  · subst i
    exact .trans _ _ _ (toCenter a) (.symm _ _ (toCenter b))
  · have he : a = b := Subtype.ext
        ((a.property.resolve_left h).1.trans (b.property.resolve_left h).1.symm)
    rw [he]
    exact .refl _

private abbrev point (a : I) := native (block a) (value ∘ block a) (fun i ↦ sq i.val)
private theorem overBase (a : I) : point a ≫ WidePullback.base (arrows (block a)) = disk 4 sq4 :=
  native_base _ _ _

private theorem agree (a b : I) (h : edges a b) :
    letI := overlap a b h
    point a ≫ select (block a) (left a b) = point b ≫ select (block b) (right a b) := by
  let := overlap a b h
  apply WidePullback.hom_ext (arrows (inter a b))
  · intro i
    simp only [select, Category.assoc, WidePullback.lift_π, native_factor]
    rfl
  · simp only [select, Category.assoc, WidePullback.lift_base, native_base]

private abbrev omitted : {i : I // ¬ ∃ a, i ∈ blocks a} := ⟨2, by
  rintro ⟨a, ha | ⟨_, ha⟩⟩
  · exact (by decide : (2 : I) ≠ 0) ha
  · exact (by decide : (2 : I) ≠ 1) ha⟩

private abbrev extensionEquiv := diskWideSparseExtensionFiberEquiv f blocks point (disk 4 sq4)
  overBase edges overlap connected agree

private def alternative (b : Bool) (i : I) : A := if i = 2 ∧ b = true then 8 else value i
private theorem altSq (b : Bool) (i : I) : alternative b i * alternative b i = 0 := by
  cases b <;> fin_cases i <;> decide

private theorem alt_block (b : Bool) (a : I) (i : blocks a) :
    alternative b i.val = value i.val := by
  have hn : i.val ≠ 2 := by
    rcases i.property with h | ⟨_,h⟩
    · rw [h]; decide
    · rw [h]; decide
  simp [alternative, hn]

private def independentExtension (b : Bool) :
    {z : PUnit ⟶ W (id : I → I) // z ≫ WidePullback.base (arrows id) = disk 4 sq4 ∧
      ∀ a, z ≫ select id (block a) = point a} := by
  refine ⟨native id (alternative b) (altSq b), native_base _ _ _, fun a ↦ ?_⟩
  apply WidePullback.hom_ext (arrows (block a))
  · intro i
    simp only [select, Category.assoc, WidePullback.lift_π, native_factor]
    apply firstOrderInfinitesimals.hom_ext
    rw [disk_coord, disk_coord]
    exact (congrArg (fun v : A ↦ (↾fun _ : PUnit ↦ ((4, v) : F))) (alt_block b a i))
  · simp only [select, Category.assoc, WidePullback.lift_base, native_base]

example : (((extensionEquiv (independentExtension false) omitted).val ≫ ι F) PUnit.unit) =
      (4, 4) ∧
    (((extensionEquiv (independentExtension true) omitted).val ≫ ι F) PUnit.unit) = (4, 8) := by
  change read id (native id (alternative false) (altSq false)) 2 = _ ∧
    read id (native id (alternative true) (altSq true)) 2 = _
  rw [read_native, read_native]
  exact ⟨rfl, rfl⟩

private def chooseDisk (v : A) (hv : v * v = 0) (i : {i : I // ¬ ∃ a, i ∈ blocks a}) :
    {y : PUnit ⟶ D F // y ≫ map (f i.val) = disk 4 sq4} := by
  refine ⟨disk (4, v) (Prod.ext sq4 hv), ?_⟩
  apply firstOrderInfinitesimals.hom_ext
  simp only [f, Category.assoc, map_ι, reassoc_of% disk_coord, disk_coord]
  rfl

private theorem inverseOmitted (v : A) (hv : v * v = 0) :
    read id (extensionEquiv.symm (chooseDisk v hv)).val 2 = (4, v) := by
  change (extensionLift f blocks point (disk 4 sq4) overBase (chooseDisk v hv) ≫
    WidePullback.π (arrows id) 2 ≫ ι F) PUnit.unit = _
  unfold extensionLift
  rw [WidePullback.lift_π_assoc, extensionLeg, dite_eq_right omitted.property]
  exact ConcreteCategory.congr_hom (disk_coord (4, v) (Prod.ext sq4 hv)) PUnit.unit

example : read id (extensionEquiv.symm (chooseDisk 4 sq4)).val 2 = (4, 4) ∧
    read id (extensionEquiv.symm (chooseDisk 8 (by decide))).val 2 = (4, 8) :=
  ⟨inverseOmitted 4 sq4, inverseOmitted 8 (by decide)⟩

private theorem inverseCovered (v : A) (hv : v * v = 0) (i : I) (hi : ∃ a, i ∈ blocks a) :
    read id (extensionEquiv.symm (chooseDisk v hv)).val i = (4, value i) := by
  change (extensionLift f blocks point (disk 4 sq4) overBase (chooseDisk v hv) ≫
    WidePullback.π (arrows id) i ≫ ι F) PUnit.unit = _
  unfold extensionLift
  rw [WidePullback.lift_π_assoc, extensionLeg, dite_eq_left hi]
  change read (block hi.choose) (point hi.choose) ⟨i, hi.choose_spec⟩ = _
  exact read_native _ _ _ _

example : read id (extensionEquiv.symm (chooseDisk 8 (by decide))).val 0 = (4, 12) ∧
    read id (extensionEquiv.symm (chooseDisk 8 (by decide))).val 1 = (4, 8) :=
  ⟨inverseCovered 8 (by decide) 0 ⟨1, Or.inl rfl⟩,
   inverseCovered 8 (by decide) 1 ⟨0, Or.inr ⟨rfl, rfl⟩⟩⟩

example : extensionEquiv (extensionEquiv.symm (chooseDisk 8 (by decide))) =
    chooseDisk 8 (by decide) := extensionEquiv.apply_symm_apply _

end SquareZeroWideSparseExtensionTests
