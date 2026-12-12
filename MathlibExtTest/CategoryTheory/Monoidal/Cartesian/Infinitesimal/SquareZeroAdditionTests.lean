/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroAddition
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DualNumber

/-! Over iterated dual numbers in characteristic two the disk sum is closed even for a
pair with nonzero mixed term. Two parameter values distinguish a nonzero distributivity
calculation from cancellation of two nonzero summands. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped CommRingObj RingObj

namespace SquareZeroAdditionTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev K := ZMod 2
private abbrev E := DualNumber K
private abbrev R := DualNumber E
private abbrev D := firstOrderInfinitesimals R

private def eps : R := TrivSqZeroExt.inl (TrivSqZeroExt.inr (1 : K))
private def eta : R := TrivSqZeroExt.inr (1 : E)

private theorem two_zero : (2 : 𝟙_ Type ⟶ R) = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  change (2 : R) = 0
  rw [← map_ofNat (algebraMap K R) 2, show (2 : K) = 0 by decide, map_zero]

private theorem twice (x : R) : x + x = 0 := by
  have ht : (2 : R) = 0 := congrArg (fun f : 𝟙_ Type ⟶ R ↦ f PUnit.unit) two_zero
  rw [← two_mul, ht, zero_mul]

private theorem eps_sq : eps * eps = 0 := by
  let inner : E := TrivSqZeroExt.inr (1 : K)
  have h : inner * inner = 0 := TrivSqZeroExt.inr_mul_inr K _ _
  calc
    eps * eps = (TrivSqZeroExt.inl (inner * inner) : R) :=
      TrivSqZeroExt.inl_mul_inl E inner inner
    _ = 0 := by rw [h, TrivSqZeroExt.inl_zero]

private theorem eta_sq : eta * eta = 0 := TrivSqZeroExt.inr_mul_inr _ _ _

private theorem mixed_ne : eps * eta ≠ 0 := by
  intro h
  have h' := congrArg (fun x : R ↦ x.snd.snd) h
  rw [eps, eta, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one] at h'
  exact (one_ne_zero : (1 : K) ≠ 0) h'

private theorem sum_sq : (eps + eta) * (eps + eta) = 0 := by
  rw [add_mul, mul_add, mul_add, eps_sq, eta_sq, zero_add, add_zero, mul_comm eta eps]
  exact twice _

private def point (f : Bool → R) (h : ∀ t, f t * f t = 0) : Bool ⟶ D :=
  firstOrderInfinitesimals.lift (↾f) (ConcreteCategory.hom_ext _ _ h)

private def a : Bool ⟶ D := point (fun t ↦ if t then eps else eta) (by
  intro t
  cases t <;> simp [eps_sq, eta_sq])
private def b : Bool ⟶ D := point (fun _ ↦ eta) (fun _ ↦ eta_sq)
private def c : Bool ⟶ D := point (fun t ↦ if t then eps + eta else eps) (by
  intro t
  cases t <;> simp [sum_sq, eps_sq])

private def read (f : Bool ⟶ D) (t : Bool) : R := (f ≫ ι R) t

private theorem read_point (f : Bool → R) (h : ∀ t, f t * f t = 0) (t : Bool) :
    read (point f h) t = f t := by
  have hcoord : point f h ≫ ι R = (↾f) := by
    unfold point
    apply lift_ι
  exact congrArg (fun g : Bool ⟶ R ↦ g t) hcoord

private def sum (x y : Bool ⟶ D) : Bool ⟶ D :=
  CartesianMonoidalCategory.lift x y ≫ firstOrderInfinitesimals.add R two_zero

private def prod (x y : Bool ⟶ D) : Bool ⟶ D :=
  CartesianMonoidalCategory.lift x y ≫ multiply R

private theorem read_sum (x y : Bool ⟶ D) (t : Bool) :
    read (sum x y) t = read x t + read y t := by
  have hcoord : firstOrderInfinitesimals.add R two_zero ≫ ι R =
      (CartesianMonoidalCategory.fst D D ≫ ι R) + (CartesianMonoidalCategory.snd D D ≫ ι R) := by
    unfold firstOrderInfinitesimals.add
    apply lift_ι
  exact congrArg (fun f : D ⊗ D ⟶ R ↦ f (x t, y t)) hcoord

private theorem read_prod (x y : Bool ⟶ D) (t : Bool) :
    read (prod x y) t = read x t * read y t := by
  have hcoord : multiply R ≫ ι R =
      (CartesianMonoidalCategory.fst D D ≫ ι R) * (CartesianMonoidalCategory.snd D D ≫ ι R) := by
    unfold multiply
    apply lift_ι
  exact congrArg (fun f : D ⊗ D ⟶ R ↦ f (x t, y t)) hcoord

-- Both maps are read on the same ordered pair with nonzero mixed product.
example : read (sum a b) true = eps + eta ∧ read (prod a b) true = eps * eta := by
  rw [read_sum, read_prod]
  simp only [a, b, read_point, ite_true]
  trivial

example : read (prod a b) true ≠ 0 := by
  rw [read_prod]
  simpa only [a, b, read_point, ite_true] using mixed_ne

-- Compute the two left distributivity paths separately from the equalizer lifts.
example : read (prod a (sum b c)) false = eps * eta ∧ read (prod a (sum b c)) true = 0 := by
  simp only [read_prod, read_sum, a, b, c, read_point, Bool.false_eq_true, ite_false, ite_true]
  constructor
  · rw [mul_add, eta_sq, zero_add, mul_comm eta eps]
  · rw [add_comm eps eta, ← add_assoc, twice eta, zero_add, eps_sq]

example : read (sum (prod a b) (prod a c)) false = eps * eta ∧
    read (sum (prod a b) (prod a c)) true = 0 := by
  simp only [read_prod, read_sum, a, b, c, read_point, Bool.false_eq_true, ite_false, ite_true]
  constructor
  · rw [eta_sq, zero_add, mul_comm eta eps]
  · rw [mul_add, eps_sq, zero_add, twice]

-- Independently compute the two right distributivity paths on the reversed triple.
example : read (prod (sum b c) a) false = eps * eta ∧ read (prod (sum b c) a) true = 0 := by
  simp only [read_prod, read_sum, a, b, c, read_point, Bool.false_eq_true, ite_false, ite_true]
  constructor
  · rw [add_mul, eta_sq, zero_add]
  · rw [add_comm eps eta, ← add_assoc, twice eta, zero_add, eps_sq]

example : read (sum (prod b a) (prod c a)) false = eps * eta ∧
    read (sum (prod b a) (prod c a)) true = 0 := by
  simp only [read_prod, read_sum, a, b, c, read_point, Bool.false_eq_true, ite_false, ite_true]
  constructor
  · rw [eta_sq, zero_add]
  · rw [add_mul, eps_sq, zero_add, twice]

example : prod a (sum b c) = sum (prod a b) (prod a c) :=
  multiply_add R two_zero a b c

example : prod (sum b c) a = sum (prod b a) (prod c a) :=
  add_multiply R two_zero b c a

example : (addGrpObj R two_zero).neg = 𝟙 D := rfl

private abbrev diskGroup : AddGrpObj D := addGrpObj R two_zero
private def flip : Bool ⟶ Bool := ↾Bool.not
private def groupNeg (x : Bool ⟶ D) : Bool ⟶ D := x ≫ diskGroup.neg
private def groupZero : Bool ⟶ D := CartesianMonoidalCategory.toUnit Bool ≫ diskGroup.zero
private def groupAdd (x y : Bool ⟶ D) : Bool ⟶ D :=
  CartesianMonoidalCategory.lift x y ≫ diskGroup.add

private theorem read_groupNeg (x : Bool ⟶ D) (t : Bool) :
    read (groupNeg x) t = read x t := rfl

private theorem read_groupZero (t : Bool) : read groupZero t = 0 := by
  change (firstOrderInfinitesimals.zero R ≫ ι R) PUnit.unit = 0
  rw [zero_ι]
  rfl

private theorem read_groupAdd (x y : Bool ⟶ D) (t : Bool) :
    read (groupAdd x y) t = read x t + read y t := read_sum x y t

private theorem read_flip (x : Bool ⟶ D) (t : Bool) : read (flip ≫ x) t = read x (!t) := rfl

-- Form the expression using the native group maps, then restrict it by Boolean negation.
example : read (flip ≫ groupAdd (groupNeg a) (groupAdd groupZero c)) true = eta + eps ∧
    read (flip ≫ groupAdd (groupNeg a) (groupAdd groupZero c)) false = eta := by
  constructor
  · rw [read_flip, read_groupAdd, read_groupNeg, read_groupAdd, read_groupZero, zero_add]
    simp only [Bool.not_true, a, c, read_point, Bool.false_eq_true, ite_false]
  · rw [read_flip, read_groupAdd, read_groupNeg, read_groupAdd, read_groupZero, zero_add]
    simp only [Bool.not_false, a, c, read_point, ite_true, ← add_assoc, twice, zero_add]

-- Restrict each input first and independently compute with the same group projections.
example : read (groupAdd (groupNeg (flip ≫ a)) (groupAdd (flip ≫ groupZero) (flip ≫ c)))
      true = eta + eps ∧
    read (groupAdd (groupNeg (flip ≫ a)) (groupAdd (flip ≫ groupZero) (flip ≫ c))) false = eta := by
  constructor
  · rw [read_groupAdd, read_groupNeg, read_groupAdd, read_flip, read_flip, read_flip,
      read_groupZero, zero_add]
    simp only [Bool.not_true, a, c, read_point, Bool.false_eq_true, ite_false]
  · rw [read_groupAdd, read_groupNeg, read_groupAdd, read_flip, read_flip, read_flip,
      read_groupZero, zero_add]
    simp only [Bool.not_false, a, c, read_point, ite_true, ← add_assoc, twice, zero_add]

end SquareZeroAdditionTest
