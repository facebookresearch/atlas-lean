/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWordCoverSharpness
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DualNumber

/-! The two singleton restrictions exist, but the repeated mixed word does not vanish. -/

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

noncomputable section

namespace HigherTupleWordCoverSharpnessTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := DualNumber (ZMod 8)
private abbrev T := 𝟙_ Type
private abbrev D (n : ℕ) := higherInfinitesimalsTuple R 2 n
private def a : R := TrivSqZeroExt.inl 2
private def b : R := TrivSqZeroExt.inr 1
private def values (j : Fin 2) : R := if j = 0 then a else b
private def x (j : Fin 2) : T ⟶ R := ↾fun _ ↦ values j
private def label (i : Fin 2) (_ : Fin 1) : Fin 2 := i
private def word (i : Fin 3) : Fin 2 := if i = 2 then 1 else 0

private lemma cube_a : a * a * a = 0 := by
  unfold a
  rw [TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inl_mul_inl]
  have h : (2 * 2 * 2 : ZMod 8) = 0 := by decide
  rw [h, TrivSqZeroExt.inl_zero]

private lemma cube_b : b * b * b = 0 := by
  have h : b * b = 0 := TrivSqZeroExt.inr_mul_inr _ _ _
  rw [h, zero_mul]

private lemma local_equations (i : Fin 2) (w : Fin 3 → Fin 1) :
    (∏ t, x (label i (w t))) = 0 := by
  apply ConcreteCategory.hom_ext
  intro p
  rw [Fin.prod_univ_three]
  change values i * values i * values i = 0
  unfold values
  split_ifs
  · exact cube_a
  · exact cube_b

private def localPoint (i : Fin 2) : T ⟶ D 1 :=
  lift R 2 1 (fun j ↦ x (label i j)) (local_equations i)

private lemma local_read (i : Fin 2) :
    (localPoint i ≫ coord R 2 1 0) PUnit.unit = values i := by
  have h : localPoint i ≫ coord R 2 1 0 = x i := by
    unfold localPoint
    rw [lift_coord]
    rfl
  exact ConcreteCategory.congr_hom h PUnit.unit

example : ((localPoint 0 ≫ coord R 2 1 0) PUnit.unit).fst = 2 ∧
    ((localPoint 1 ≫ coord R 2 1 0) PUnit.unit).snd = 1 := by
  rw [local_read, local_read]
  exact ⟨rfl, rfl⟩

example : ¬ CoversWords 2 label := by
  intro h
  obtain ⟨i, w, hw⟩ := h word
  have h₀ : i = 0 := hw 0
  have h₁ : i = 1 := hw 2
  exact (by decide : (0 : Fin 2) ≠ 1) (h₀.symm.trans h₁)

private lemma mixed_read : ((∏ t, x (word t)) PUnit.unit).snd = 4 := by
  rw [Fin.prod_univ_three]
  change (a * a * b).snd = 4
  rfl

example : (∏ t, x (word t)) ≠ 0 := by
  intro h
  have hm := ConcreteCategory.congr_hom h PUnit.unit
  have hs := congrArg TrivSqZeroExt.snd hm
  change ((∏ t, x (word t)) PUnit.unit).snd = 0 at hs
  rw [mixed_read] at hs
  exact (by decide : (4 : ZMod 8) ≠ 0) hs

-- If the full block is included, its native word law detects the obstruction.
example : CoversWords 2 (fun _ : Unit ↦ (id : Fin 2 → Fin 2)) :=
  fun w ↦ ⟨(), w, fun _ ↦ rfl⟩

example : ¬ ∃ z : T ⟶ D 2, ∀ j, z ≫ coord R 2 2 j = x (id j) := by
  rintro ⟨z, hz⟩
  have h := prod_coord R 2 2 z word
  simp only [hz, id_eq] at h
  have hs := congrArg TrivSqZeroExt.snd (ConcreteCategory.congr_hom h PUnit.unit)
  change ((∏ t, x (word t)) PUnit.unit).snd = 0 at hs
  rw [mixed_read] at hs
  exact (by decide : (4 : ZMod 8) ≠ 0) hs

-- The actual selection maps cannot simultaneously recover these two singleton points.
example : ¬ ∃ z : T ⟶ D 2, ∀ i, z ≫ select R 2 (label i) = localPoint i := by
  rintro ⟨z, hz⟩
  have hcoord (i : Fin 2) : z ≫ coord R 2 2 i = x i := by
    calc
      z ≫ coord R 2 2 i = (z ≫ select R 2 (label i)) ≫ coord R 2 1 0 := by
        rw [Category.assoc, select_coord]
        rfl
      _ = x i := by rw [hz, localPoint, lift_coord]; rfl
  have h := prod_coord R 2 2 z word
  simp only [hcoord] at h
  have hs := congrArg TrivSqZeroExt.snd (ConcreteCategory.congr_hom h PUnit.unit)
  change ((∏ t, x (word t)) PUnit.unit).snd = 0 at hs
  rw [mixed_read] at hs
  exact (by decide : (4 : ZMod 8) ≠ 0) hs

end HigherTupleWordCoverSharpnessTest
