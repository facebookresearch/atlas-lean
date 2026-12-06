/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleConcat
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DualNumber

/-!
Two independent square-zero directions in the iterated dual numbers concatenate to an
order-two tuple. Their nonzero mixed product prevents that tuple from having order one.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open CartesianMonoidalCategory (fst snd)
open scoped CommRingObj RingObj DualNumber

namespace HigherTupleConcatTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := DualNumber (ZMod 2)
private abbrev R := DualNumber A
private abbrev D (order arity : ℕ) := higherInfinitesimalsTuple R order arity
private abbrev T := 𝟙_ Type

private def inner : A := TrivSqZeroExt.inr 1
private def first : R := TrivSqZeroExt.inl inner
private def second : R := TrivSqZeroExt.inr 1

private theorem first_sq : first * first = 0 := by
  have h : inner * inner = 0 := TrivSqZeroExt.inr_mul_inr _ _ _
  calc
    first * first = (TrivSqZeroExt.inl (inner * inner) : R) :=
      TrivSqZeroExt.inl_mul_inl A inner inner
    _ = 0 := by rw [h, TrivSqZeroExt.inl_zero]

private theorem second_sq : second * second = 0 := TrivSqZeroExt.inr_mul_inr _ _ _

private theorem mixed_ne_zero : first * second ≠ 0 := by
  rw [first, second, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
  intro h
  have h' := congrArg (fun x : R ↦ x.snd.snd) h
  simp [inner] at h'

private def point (a : R) (ha : a * a = 0) : T ⟶ D 1 1 :=
  higherInfinitesimalsTuple.lift R 1 1 (fun _ ↦ ↾fun _ ↦ a) (by
    intro word
    apply ConcreteCategory.hom_ext
    intro stage
    rw [Fin.prod_univ_two]
    exact ha)

private theorem point_read (a : R) (ha : a * a = 0) (i : Fin 1) :
    (point a ha ≫ coord R 1 1 i) PUnit.unit = a :=
  ConcreteCategory.congr_hom (lift_coord R 1 1 _ _ i) PUnit.unit

private abbrev leftPoint := point first first_sq
private abbrev rightPoint := point second second_sq
private abbrev pairPoint := CartesianMonoidalCategory.lift leftPoint rightPoint
private abbrev joint : T ⟶ D 2 2 := pairPoint ≫ concat R 1 1 1 1

private def read {order : ℕ} (x : T ⟶ D order 2) (i : Fin 2) : R :=
  (x ≫ coord R order 2 i) PUnit.unit

private theorem read_first : read joint 0 = first := by
  change (pairPoint ≫ concat R 1 1 1 1 ≫ coord R (1 + 1) (1 + 1) (Fin.castAdd 1 0))
    PUnit.unit = first
  rw [concat_coord, Fin.append_left, CartesianMonoidalCategory.lift_fst_assoc]
  exact point_read first first_sq 0

private theorem read_second : read joint 1 = second := by
  change (pairPoint ≫ concat R 1 1 1 1 ≫ coord R (1 + 1) (1 + 1) (Fin.natAdd 1 0))
    PUnit.unit = second
  rw [concat_coord, Fin.append_right, CartesianMonoidalCategory.lift_snd_assoc]
  exact point_read second second_sq 0

example : read joint 0 * read joint 1 ≠ 0 := by
  rw [read_first, read_second]
  exact mixed_ne_zero

private abbrev restrict : D 2 2 ⟶ D 2 1 ⊗ D 2 1 := blockRestriction R 2 (m := 1) (n := 1)

example : (joint ≫ restrict ≫ fst (D 2 1) (D 2 1) ≫ coord R 2 1 0) PUnit.unit = first := by
  have h : concat R 1 1 1 1 ≫ restrict ≫ fst (D 2 1) (D 2 1) ≫ coord R 2 1 0 =
      fst (D 1 1) (D 1 1) ≫ coord R 1 1 0 :=
    concat_blockRestriction_fst_coord R 1 1 1 1 0
  change (pairPoint ≫ concat R 1 1 1 1 ≫ restrict ≫ fst (D 2 1) (D 2 1) ≫ coord R 2 1 0)
    PUnit.unit = first
  rw [h, CartesianMonoidalCategory.lift_fst_assoc]
  exact point_read first first_sq 0

example : (joint ≫ restrict ≫ snd (D 2 1) (D 2 1) ≫ coord R 2 1 0) PUnit.unit = second := by
  have h : concat R 1 1 1 1 ≫ restrict ≫ snd (D 2 1) (D 2 1) ≫ coord R 2 1 0 =
      snd (D 1 1) (D 1 1) ≫ coord R 1 1 0 :=
    concat_blockRestriction_snd_coord R 1 1 1 1 0
  change (pairPoint ≫ concat R 1 1 1 1 ≫ restrict ≫ snd (D 2 1) (D 2 1) ≫ coord R 2 1 0)
    PUnit.unit = second
  rw [h, CartesianMonoidalCategory.lift_snd_assoc]
  exact point_read second second_sq 0

/-- No order-one tuple has the coordinates of this order-two concatenation. -/
example : ¬ ∃ x : T ⟶ D 1 2, ∀ i, read x i = read joint i := by
  rintro ⟨x, hx⟩
  have h := prod_coord R 1 2 x (id : Fin 2 → Fin 2)
  rw [Fin.prod_univ_two] at h
  have hv : read x 0 * read x 1 = 0 := ConcreteCategory.congr_hom h PUnit.unit
  rw [hx 0, hx 1, read_first, read_second] at hv
  exact mixed_ne_zero hv

end HigherTupleConcatTest
