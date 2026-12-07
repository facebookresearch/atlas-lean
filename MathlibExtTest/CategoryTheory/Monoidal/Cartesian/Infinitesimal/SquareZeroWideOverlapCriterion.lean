/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideOverlapCriterion
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideFactorFamilyTests
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
All three blocks contain factor zero. Only blocks zero and one have a selected overlap.
The first two blocks lift base `4` with second coordinate `12`; the isolated block instead
has second coordinate `8`. Both lifts are nonzero and square to zero.
-/

noncomputable section

open CategoryTheory Limits firstOrderInfinitesimals
open scoped RingObj

namespace SquareZeroWideOverlapCriterionTest

open SquareZeroWideFactorFamilyTests (A F I D proj f arrows W select disk sq4 native native_base
  native_factor read_native read_selected)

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

example : edges 0 1 ∧ ¬ edges 1 2 := ⟨⟨rfl, rfl⟩, by unfold edges; decide⟩

private def coordinate (a : I) : A := if a = 2 then 8 else 12
private theorem sq (a : I) : coordinate a * coordinate a = 0 := by
  unfold coordinate
  split <;> decide

private abbrev points (a : I) := native (block a) (fun _ ↦ coordinate a) (fun _ ↦ sq a)
private theorem pointsBase (a : I) :
    points a ≫ WidePullback.base (arrows (block a)) = disk 4 sq4 := native_base _ _ _

private theorem agreement (a b : I) (e : edges a b) :
    letI := overlap a b e
    points a ≫ select (block a) (left a b) = points b ≫ select (block b) (right a b) := by
  have ha := e.1
  have hb := e.2
  subst a
  subst b
  let := overlap 0 1 e
  apply WidePullback.hom_ext (arrows (inter 0 1))
  · intro j
    simp only [select, Category.assoc, WidePullback.lift_π, native_factor]
    rfl
  · simp only [select, Category.assoc, WidePullback.lift_base, native_base]

private abbrev readFactor {J : Type} (u : J → I) (z : PUnit ⟶ W u) (j : J) :=
  SquareZeroWideFactorFamilyTests.read u z j

example : readFactor (block 0) (points 0) ⟨0, trivial⟩ = (4, 12) ∧
     readFactor (block 2) (points 2) ⟨0, trivial⟩ = (4, 8) :=
  ⟨read_native _ _ _ _, read_native _ _ _ _⟩

private theorem nongluing : ¬ ∃ z : PUnit ⟶ W (id : I → I),
    ∀ a, z ≫ select (id : I → I) (block a) = points a := by
  rintro ⟨z, hz⟩
  have readBlock (a : I) : readFactor id z 0 = (4, coordinate a) := by
    let j : blocks a := ⟨0, trivial⟩
    have h := congrArg (fun p ↦ readFactor (block a) p j) (hz a)
    exact (read_selected id (block a) z j).symm.trans (h.trans (read_native _ _ _ _))
  have h : ((4, 12) : F) = (4, 8) := (readBlock 0).symm.trans (readBlock 2)
  exact (by decide : ((4, 12) : F) ≠ (4, 8)) h

example : ¬ ∃ z : PUnit ⟶ W (id : I → I),
    ∀ a, z ≫ select (id : I → I) (block a) = points a := nongluing

private abbrev occurs (i : I) := {a : I // i ∈ blocks a}
private abbrev path (i : I) := Relation.EqvGen (fun a b : occurs i ↦ edges a.val b.val)

example : ¬ path 0 ⟨0, trivial⟩ ⟨2, trivial⟩ := by
  have preserve {a b : occurs 0} (h : path 0 a b) : (a.val = 2) ↔ (b.val = 2) := by
    induction h with
    | rel a b h =>
      rw [h.1, h.2]
      decide
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  intro h
  exact (by decide : (0 : I) ≠ 2) ((preserve h).mpr rfl)

private def initial (_ : I) : {x : PUnit ⟶ D F // x ≫ map proj = disk 4 sq4} := by
  let fullPoint := native (id : I → I) (fun _ ↦ 12) (fun _ ↦ by decide)
  refine ⟨fullPoint ≫ WidePullback.π (arrows id) 0, ?_⟩
  rw [Category.assoc, WidePullback.π_arrow]
  exact native_base _ _ _

example : ¬ ∀ i : I, (∀ a b : occurs i, path i a b) ∨
    Subsingleton {x : PUnit ⟶ D F // x ≫ map proj = disk 4 sq4} := by
  intro h
  have allGlue := (diskWide_selectedOverlap_glues_iff f blocks edges overlap (disk 4 sq4)
    (fun _ ↦ ⟨0, trivial⟩) initial).2 h
  obtain ⟨z, _, hz⟩ := allGlue points pointsBase agreement
  exact nongluing ⟨z, hz⟩

end SquareZeroWideOverlapCriterionTest
