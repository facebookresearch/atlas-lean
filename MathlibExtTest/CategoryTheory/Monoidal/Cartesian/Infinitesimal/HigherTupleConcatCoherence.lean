/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleConcatCoherence
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DualNumber

/-!
Three independent square-zero directions in iterated dual numbers retain their order in
both bracketings of concatenation. Their triple product is nonzero. Exchanging the first
two directions changes the coordinate order, whether done by a permutation or by a braiding.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open CartesianMonoidalCategory (lift_whiskerLeft_assoc lift_whiskerRight_assoc)
open scoped CommRingObj RingObj DualNumber

namespace HigherTupleConcatCoherenceTest

private abbrev Base := ZMod 2
private abbrev OneDisk := DualNumber Base
private abbrev TwoDisks := DualNumber OneDisk
private abbrev R := DualNumber TwoDisks

local instance : CommRing OneDisk := TrivSqZeroExt.commRing (R := Base) (M := Base)
local instance : CommRing TwoDisks := TrivSqZeroExt.commRing (R := OneDisk) (M := OneDisk)
local instance : CommRing R := TrivSqZeroExt.commRing (R := TwoDisks) (M := TwoDisks)
local instance : CommRingObj (C := Type) R := PointwiseRingTest.typeCommRingObj R

private abbrev D (order arity : ℕ) := higherInfinitesimalsTuple R order arity
private abbrev T := 𝟙_ Type
private abbrev pair := @CartesianMonoidalCategory.lift Type _ _

private def firstInOne : OneDisk := TrivSqZeroExt.inr 1
private def firstInTwo : TwoDisks := TrivSqZeroExt.inl firstInOne
private def secondInTwo : TwoDisks := TrivSqZeroExt.inr 1
private def first : R := TrivSqZeroExt.inl firstInTwo
private def second : R := TrivSqZeroExt.inl secondInTwo
private def third : R := TrivSqZeroExt.inr 1

private theorem inl_sq_zero {A : Type*} [CommRing A] (x : A) (h : x * x = 0) :
    (TrivSqZeroExt.inl x : DualNumber A) * TrivSqZeroExt.inl x = 0 := by
  calc
    _ = (TrivSqZeroExt.inl (x * x) : DualNumber A) := TrivSqZeroExt.inl_mul_inl A x x
    _ = 0 := by rw [h, TrivSqZeroExt.inl_zero]

private theorem first_sq : first * first = 0 :=
  inl_sq_zero firstInTwo (inl_sq_zero firstInOne (TrivSqZeroExt.inr_mul_inr _ _ _))

private theorem second_sq : second * second = 0 :=
  inl_sq_zero secondInTwo (TrivSqZeroExt.inr_mul_inr _ _ _)

private theorem third_sq : third * third = 0 := TrivSqZeroExt.inr_mul_inr _ _ _

private theorem triple_ne_zero : (first * second) * third ≠ 0 := by
  rw [first, second, third, TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inl_mul_inr,
    smul_eq_mul, mul_one, firstInTwo, secondInTwo, TrivSqZeroExt.inl_mul_inr,
    smul_eq_mul, mul_one]
  intro h
  have h' := congrArg (fun x : R ↦ x.snd.snd.snd) h
  simp [firstInOne] at h'

private theorem first_ne_second : first ≠ second := by
  intro h
  apply triple_ne_zero
  rw [h, second_sq, zero_mul]

private def point (a : R) (ha : a * a = 0) : T ⟶ D 1 1 :=
  higherInfinitesimalsTuple.lift R 1 1 (fun _ ↦ ↾fun _ ↦ a) (by
    intro word
    apply ConcreteCategory.hom_ext
    intro stage
    rw [Fin.prod_univ_two]
    exact ha)

private def read {order arity : ℕ} (x : T ⟶ D order arity) (i : Fin arity) : R :=
  (x ≫ coord R order arity i) PUnit.unit

private theorem read_point (a : R) (ha : a * a = 0) (i : Fin 1) : read (point a ha) i = a :=
  ConcreteCategory.congr_hom (lift_coord R 1 1 _ _ i) PUnit.unit

private abbrev firstPoint := point first first_sq
private abbrev secondPoint := point second second_sq
private abbrev thirdPoint := point third third_sq

private def append {k l m n : ℕ} (x : T ⟶ D k m) (y : T ⟶ D l n) : T ⟶ D (k + l) (m + n) :=
  pair x y ≫ concat R k l m n

private theorem read_append_left {k l m n : ℕ} (x : T ⟶ D k m) (y : T ⟶ D l n) (i : Fin m) :
    read (append x y) (Fin.castAdd n i) = read x i := by
  unfold read append
  rw [Category.assoc, concat_coord, Fin.append_left, CartesianMonoidalCategory.lift_fst_assoc]

private theorem read_append_right {k l m n : ℕ} (x : T ⟶ D k m) (y : T ⟶ D l n) (i : Fin n) :
    read (append x y) (Fin.natAdd m i) = read y i := by
  unfold read append
  rw [Category.assoc, concat_coord, Fin.append_right, CartesianMonoidalCategory.lift_snd_assoc]

private abbrev triple : T ⟶ (D 1 1 ⊗ D 1 1) ⊗ D 1 1 :=
  pair (pair firstPoint secondPoint) thirdPoint

private abbrev leftPath : T ⟶ D (1 + (1 + 1)) (1 + (1 + 1)) :=
  triple ≫ concat R 1 1 1 1 ▷ D 1 1 ≫ concat R (1 + 1) 1 (1 + 1) 1 ≫
    (castIso R (Nat.add_assoc 1 1 1) (Nat.add_assoc 1 1 1)).hom

private abbrev rightPath : T ⟶ D (1 + (1 + 1)) (1 + (1 + 1)) :=
  triple ≫ (α_ (D 1 1 : Type) (D 1 1) (D 1 1)).hom ≫
    (D 1 1 : Type) ◁ concat R 1 1 1 1 ≫ concat R 1 (1 + 1) 1 (1 + 1)

example : leftPath = rightPath := by
  unfold leftPath rightPath
  rw [concat_assoc R 1 1 1 1 1 1]

private theorem read_left (i : Fin (1 + (1 + 1))) : read leftPath i =
    read (append (append firstPoint secondPoint) thirdPoint)
      (Fin.cast (Nat.add_assoc 1 1 1).symm i) := by
  unfold read leftPath append triple
  simp only [Category.assoc, castIso_hom_coord, lift_whiskerRight_assoc]

private theorem read_right (i : Fin (1 + (1 + 1))) : read rightPath i =
    read (append firstPoint (append secondPoint thirdPoint)) i := by
  have h : triple ≫ (α_ (D 1 1 : Type) (D 1 1) (D 1 1)).hom =
      pair firstPoint (pair secondPoint thirdPoint) := by
    apply ConcreteCategory.hom_ext
    intro stage
    rfl
  unfold read rightPath append
  simp only [Category.assoc]
  rw [← Category.assoc triple, h, lift_whiskerLeft_assoc]

private theorem left_values : (read leftPath 0, read leftPath 1, read leftPath 2) =
    (first, second, third) := by
  rw [read_left, read_left, read_left]
  change (read _ (Fin.castAdd 1 (Fin.castAdd 1 0)),
    read _ (Fin.castAdd 1 (Fin.natAdd 1 0)), read _ (Fin.natAdd 2 0)) = _
  rw [read_append_left, read_append_left, read_append_left, read_append_right,
    read_append_right, read_point, read_point, read_point]

private theorem right_values : (read rightPath 0, read rightPath 1, read rightPath 2) =
    (first, second, third) := by
  rw [read_right, read_right, read_right]
  change (read _ (Fin.castAdd 2 0), read _ (Fin.natAdd 1 (Fin.castAdd 1 0)),
    read _ (Fin.natAdd 1 (Fin.natAdd 1 0))) = _
  rw [read_append_left, read_append_right, read_append_left, read_append_right,
    read_append_right, read_point, read_point, read_point]

example : (read leftPath 0 * read leftPath 1) * read leftPath 2 ≠ 0 :=
  (congrArg (fun a : R × R × R ↦ (a.1 * a.2.1) * a.2.2) left_values) ▸ triple_ne_zero

example : (read rightPath 0 * read rightPath 1) * read rightPath 2 ≠ 0 :=
  (congrArg (fun a : R × R × R ↦ (a.1 * a.2.1) * a.2.2) right_values) ▸ triple_ne_zero

private abbrev permuted : T ⟶ D 2 2 :=
  append firstPoint secondPoint ≫ select R 2 (finAddFlip (m := 1) (n := 1))

private abbrev swapped : T ⟶ D 2 2 :=
  pair firstPoint secondPoint ≫ (β_ (D 1 1 : Type) (D 1 1)).hom ≫ concat R 1 1 1 1 ≫
    (castIso R (Nat.add_comm 1 1) rfl).hom

example : permuted = swapped := by
  unfold permuted append swapped
  rw [Category.assoc, concat_swap R 1 1 1 1]

private theorem permuted_values : (read permuted 0, read permuted 1) = (second, first) := by
  have h (i : Fin 2) : read permuted i = read (append firstPoint secondPoint) (finAddFlip i) := by
    simp only [read, permuted, Category.assoc, select_coord]
  rw [h, h]
  change (read _ (Fin.natAdd 1 0), read _ (Fin.castAdd 1 0)) = _
  rw [read_append_right, read_append_left, read_point, read_point]

example : (read swapped 0, read swapped 1) = (second, first) := by
  have hb : pair firstPoint secondPoint ≫ (β_ (D 1 1 : Type) (D 1 1)).hom =
      pair secondPoint firstPoint := by
    apply ConcreteCategory.hom_ext
    intro stage
    rfl
  have h (i : Fin 2) : read swapped i = read (append secondPoint firstPoint) i := by
    unfold read swapped append
    simp only [Category.assoc, castIso_hom_coord]
    rw [← Category.assoc (pair firstPoint secondPoint), hb]
    rfl
  rw [h, h]
  change (read _ (Fin.castAdd 1 0), read _ (Fin.natAdd 1 0)) = _
  rw [read_append_left, read_append_right, read_point, read_point]

example : read permuted 0 ≠ read (append firstPoint secondPoint) 0 := by
  rw [show read permuted 0 = second from congrArg Prod.fst permuted_values]
  change second ≠ read (append firstPoint secondPoint) (Fin.castAdd 1 0)
  rw [read_append_left, read_point]
  exact first_ne_second.symm

end HigherTupleConcatCoherenceTest
