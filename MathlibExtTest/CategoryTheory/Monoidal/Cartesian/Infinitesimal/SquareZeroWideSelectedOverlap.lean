/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideSelectedOverlap
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideFactorFamilyTests
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Tactic.FinCases

/-!
Three blocks contain the first factor. Only the edges from block zero to one and one to two
have overlap data. The first and last blocks share that factor without a supplied overlap.
The independent block lifts have second coordinates `12`, `4`, and `8` over base `4`.
-/

noncomputable section

open CategoryTheory Limits firstOrderInfinitesimals
open scoped RingObj AddMonObj

namespace SquareZeroWideSelectedOverlapTest

open SquareZeroWideFactorFamilyTests (A F I D proj f arrows W select disk disk_coord sq4
  native native_base native_factor read_native)

attribute [local instance] PointwiseRingTest.typeCommRingObj

private def blocks (a : I) : Set I := {i | i = 0 ∨ (a = 0 ∧ i = 1) ∨ (a = 2 ∧ i = 2)}
private def edges (a b : I) : Prop := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
private def val (i : I) : A := ![12, 4, 8] i
private theorem sq (i : I) : val i * val i = 0 := by fin_cases i <;> decide
private abbrev block (a : I) : blocks a → I := Subtype.val
private abbrev inter (a b : I) : (blocks a ∩ blocks b : Set I) → I := Subtype.val
private abbrev oneBlock : {a : I // (0 : I) ∈ blocks a} := ⟨1, Or.inl rfl⟩
private abbrev left (a b : I) :=
  Set.inclusion (Set.inter_subset_left (s := blocks a) (t := blocks b))
private abbrev right (a b : I) :=
  Set.inclusion (Set.inter_subset_right (s := blocks a) (t := blocks b))

private theorem overlap (a b : I) (_ : edges a b) :
    HasWidePullback (D A) (fun _ : (blocks a ∩ blocks b : Set I) ↦ D F) (arrows (inter a b)) :=
  inferInstance

example : edges 0 1 ∧ edges 1 2 := ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
example : ¬ edges 0 2 ∧ (0 : I) ∈ blocks 0 ∩ blocks 2 := by
  exact ⟨by unfold edges; decide, ⟨Or.inl rfl, Or.inl rfl⟩⟩

private theorem cover (i : I) : ∃ a, i ∈ blocks a := by
  fin_cases i
  · exact ⟨1, Or.inl rfl⟩
  · exact ⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨2, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

private theorem toCenter (a : {a : I // (0 : I) ∈ blocks a}) :
    Relation.EqvGen (fun a b : {a : I // (0 : I) ∈ blocks a} ↦ edges a.val b.val) a oneBlock := by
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
  · have eq : a = b := by
      apply Subtype.ext
      have ha := a.property
      have hb := b.property
      change i = 0 ∨ (a.val = 0 ∧ i = 1) ∨ (a.val = 2 ∧ i = 2) at ha
      change i = 0 ∨ (b.val = 0 ∧ i = 1) ∨ (b.val = 2 ∧ i = 2) at hb
      rcases ha.resolve_left h with ⟨ha, hi⟩ | ⟨ha, hi⟩ <;>
        rcases hb.resolve_left h with ⟨hb, hj⟩ | ⟨hb, hj⟩
      · exact ha.trans hb.symm
      · exact False.elim ((by decide : (1 : I) ≠ 2) (hi.symm.trans hj))
      · exact False.elim ((by decide : (2 : I) ≠ 1) (hi.symm.trans hj))
      · exact ha.trans hb.symm
    rw [eq]
    exact .refl _

private abbrev point (a : I) := native (block a) (val ∘ block a) (fun i ↦ sq i.val)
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

private abbrev glued := glueSelected f blocks point (disk 4 sq4) overBase cover

private abbrev readFactor {J : Type} (u : J → I) (z : PUnit ⟶ W u) (j : J) :=
  SquareZeroWideFactorFamilyTests.read u z j

private theorem readActual (i : I) : readFactor id glued i = (4, val i) := by
  unfold readFactor SquareZeroWideFactorFamilyTests.read
  change (glueSelected f blocks point (disk 4 sq4) overBase cover ≫
    WidePullback.π (arrows id) i ≫ ι F) PUnit.unit = _
  unfold glueSelected
  rw [WidePullback.lift_π_assoc]
  change readFactor (block (cover i).choose) (point (cover i).choose) ⟨i, (cover i).choose_spec⟩ = _
  exact read_native _ _ _ _

example : readFactor id glued 0 = (4, 12) ∧
    readFactor id glued 1 = (4, 4) ∧ readFactor id glued 2 = (4, 8) :=
  ⟨readActual 0, readActual 1, readActual 2⟩

example : (glued ≫ WidePullback.base (arrows id) ≫ ι A) PUnit.unit = 4 := by
  unfold glued glueSelected
  rw [WidePullback.lift_base_assoc]
  exact ConcreteCategory.congr_hom (disk_coord (4 : A) sq4) PUnit.unit

example : ∃! z : PUnit ⟶ W (id : I → I),
    z ≫ WidePullback.base (arrows id) = disk 4 sq4 ∧
    ∀ a, z ≫ select (id : I → I) (block a) = point a :=
  existsUnique_diskWide_of_selectedOverlapLimits f blocks point (disk 4 sq4) overBase cover
    edges overlap connected agree

private abbrev emptyBlocks (a : Empty) : Set Empty := a.elim
private abbrev emptyF (_ : Empty) := proj
private def emptyGlued := glueSelected (T := PUnit) emptyF emptyBlocks (fun a ↦ a.elim)
  (disk (8 : A) (by decide)) (fun a ↦ a.elim) (fun i ↦ i.elim)

example : (emptyGlued ≫ WidePullback.base (fun _ : Empty ↦ map proj) ≫ ι A) PUnit.unit = 8 := by
  unfold emptyGlued glueSelected
  rw [WidePullback.lift_base_assoc]
  exact ConcreteCategory.congr_hom (disk_coord (8 : A) (by decide)) PUnit.unit

end SquareZeroWideSelectedOverlapTest
