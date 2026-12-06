/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleBlockRestriction
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DualNumber

/-! # Mixed cubic equations for two order-two blocks -/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open CartesianMonoidalCategory (fst snd)
open scoped RingObj CommRingObj DualNumber

namespace HigherTupleBlockRestrictionTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev B := ZMod 8
private abbrev R := DualNumber B
private abbrev D := higherInfinitesimalsTuple R 2 1
private abbrev E := higherInfinitesimalsTuple R 2 2
private abbrev T := 𝟙_ Type

private def two : R := TrivSqZeroExt.inl (2 : B)
private def four : R := TrivSqZeroExt.inl (4 : B)
private def eps : R := TrivSqZeroExt.inr (1 : B)

private theorem two_cube : two * two * two = 0 := by
  have h : (2 : B) * 2 * 2 = 0 := by decide
  calc
    two * two * two = (TrivSqZeroExt.inl ((2 : B) * 2) : R) * two :=
      congrArg (· * two) (TrivSqZeroExt.inl_mul_inl B 2 2)
    _ = (TrivSqZeroExt.inl ((2 : B) * 2 * 2) : R) := TrivSqZeroExt.inl_mul_inl B _ _
    _ = 0 := by rw [h, TrivSqZeroExt.inl_zero]

private theorem four_sq : four * four = 0 := by
  have h : (4 : B) * 4 = 0 := by decide
  calc
    four * four = (TrivSqZeroExt.inl ((4 : B) * 4) : R) := TrivSqZeroExt.inl_mul_inl B 4 4
    _ = 0 := by rw [h, TrivSqZeroExt.inl_zero]

private theorem eps_sq : eps * eps = 0 := TrivSqZeroExt.inr_mul_inr _ _ _

private theorem two_mixed_read : two * two * eps = TrivSqZeroExt.inr (4 : B) := by
  have h : (2 : B) * 2 = 4 := by decide
  unfold two eps
  rw [TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one, h]

private theorem four_eps_ne_zero : (TrivSqZeroExt.inr (4 : B) : R) ≠ 0 := by
  intro h
  exact (by decide : (4 : B) ≠ 0) (congrArg (fun a : R ↦ a.snd) h)

private theorem two_mixed : two * two * eps ≠ 0 :=
  fun h ↦ four_eps_ne_zero (two_mixed_read.symm.trans h)

example : four * eps ≠ 0 := by
  have h : four * eps = TrivSqZeroExt.inr (4 : B) := by
    unfold four eps
    rw [TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
  rw [h]
  exact four_eps_ne_zero

private def point (a : R) (ha : a * a * a = 0) : T ⟶ D :=
  higherInfinitesimalsTuple.lift R 2 1 (fun _ ↦ ↾fun _ ↦ a) (by
    intro w
    apply ConcreteCategory.hom_ext
    intro t
    rw [Fin.prod_univ_three]
    exact ha)

private theorem point_read (a : R) (ha : a * a * a = 0) (j : Fin 1) :
    (point a ha ≫ coord R 2 1 j) PUnit.unit = a := by
  unfold point
  rw [lift_coord]
  rfl

private abbrev x := point two two_cube
private abbrev y := point eps (by rw [eps_sq, zero_mul])
private abbrev compatibleX := point four (by rw [four_sq, zero_mul])
private abbrev restrict : E ⟶ D ⊗ D := blockRestriction R 2 (m := 1) (n := 1)

private theorem block_read (a b : R) (ha : a * a * a = 0) (hb : b * b * b = 0) :
    ∀ i : Fin 2,
      blockCoords R 2 (point a ha) (point b hb) i PUnit.unit = if i = 0 then a else b := by
  intro i
  refine Fin.addCases (m := 1) (n := 1) (fun j ↦ ?_) (fun j ↦ ?_) i
  · fin_cases j
    rw [blockCoords, Fin.append_left, point_read]
    rfl
  · fin_cases j
    rw [blockCoords, Fin.append_right, point_read]
    rfl

private abbrev badWord : Fin 3 → Fin 2 := ![0, 0, 1]
private theorem badWord_mixed : MixedWord (m := 1) (n := 1) badWord :=
  ⟨⟨0, 0, rfl⟩, ⟨2, 0, rfl⟩⟩

example : ¬ ∃ z : T ⟶ E, z ≫ restrict = CartesianMonoidalCategory.lift x y := by
  rintro ⟨z, hz⟩
  have hh := (existsUnique_blockLift_iff R 2 x y).mp
    ⟨z, hz, fun w hw ↦ (cancel_mono restrict).mp (hw.trans hz.symm)⟩ badWord badWord_mixed
  have hh' := ConcreteCategory.congr_hom hh PUnit.unit
  rw [Fin.prod_univ_three] at hh'
  change (blockCoords R 2 x y 0 PUnit.unit * blockCoords R 2 x y 0 PUnit.unit) *
    blockCoords R 2 x y 1 PUnit.unit = 0 at hh'
  simp only [block_read] at hh'
  exact two_mixed hh'

private theorem compatible_mixed (word : Fin 3 → Fin 2) (_ : MixedWord (m := 1) (n := 1) word) :
    ∏ j, blockCoords R 2 compatibleX y (word j) = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  rw [Fin.prod_univ_three]
  change (blockCoords R 2 compatibleX y (word 0) PUnit.unit *
    blockCoords R 2 compatibleX y (word 1) PUnit.unit) *
      blockCoords R 2 compatibleX y (word 2) PUnit.unit = 0
  simp only [block_read]
  split <;> split <;> split <;>
    simp [four_sq, eps_sq, mul_assoc, mul_comm four eps, ← mul_assoc eps eps four]

private abbrev joint := blockLift R 2 compatibleX y compatible_mixed

example : joint ≫ restrict = CartesianMonoidalCategory.lift compatibleX y :=
  blockLift_blockRestriction R 2 compatibleX y compatible_mixed

example : (joint ≫ coord R 2 2 0) PUnit.unit = four ∧
    (joint ≫ coord R 2 2 1) PUnit.unit = eps := by
  constructor <;> rw [blockLift_coord, block_read] <;> rfl

example : (joint ≫ restrict ≫ fst D D ≫ coord R 2 1 0) PUnit.unit = four ∧
    (joint ≫ restrict ≫ snd D D ≫ coord R 2 1 0) PUnit.unit = eps := by
  constructor
  · rw [blockRestriction_fst_assoc, select_coord, blockLift_coord]
    exact (block_read _ _ _ _ 0).trans rfl
  · rw [blockRestriction_snd_assoc, select_coord, blockLift_coord]
    exact (block_read _ _ _ _ 1).trans rfl

end HigherTupleBlockRestrictionTest
