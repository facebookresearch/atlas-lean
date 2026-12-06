/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroProductRing
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DualNumber

/-! # The square-zero disk of a product of two nonreduced rings -/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open CartesianMonoidalCategory (fst snd tensorProductIsBinaryProduct)
open scoped CommRingObj RingObj DualNumber

namespace SquareZeroProductRingTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev S := DualNumber (ZMod 2)
private abbrev R := DualNumber S
private abbrev P := R × S
private abbrev D (A : Type) [CommRing A] := firstOrderInfinitesimals A
private abbrev T := 𝟙_ Type
private abbrev left : P ⟶ R := fst R S
private abbrev right : P ⟶ S := snd R S

private instance : IsRingHom left where
  zero_hom := rfl
  one_hom := rfl
  add_hom := rfl
  mul_hom := rfl

private instance : IsRingHom right where
  zero_hom := rfl
  one_hom := rfl
  add_hom := rfl
  mul_hom := rfl

private abbrev comparison : D P ≅ D R ⊗ D S :=
  productDiskIso left right (tensorProductIsBinaryProduct R S)

private def inner : S := TrivSqZeroExt.inr 1
private def epsilon : R := TrivSqZeroExt.inl inner
private def eta : R := TrivSqZeroExt.inr 1

private theorem inner_sq : inner * inner = 0 := TrivSqZeroExt.inr_mul_inr _ _ _
private theorem eta_sq : eta * eta = 0 := TrivSqZeroExt.inr_mul_inr _ _ _

private theorem epsilon_sq : epsilon * epsilon = 0 := by
  calc
    epsilon * epsilon = (TrivSqZeroExt.inl (inner * inner) : R) :=
      TrivSqZeroExt.inl_mul_inl S inner inner
    _ = 0 := by rw [inner_sq, TrivSqZeroExt.inl_zero]

private theorem inner_ne_zero : inner ≠ 0 := by
  intro h
  have hh := congrArg (fun x : S ↦ x.snd) h
  simp [inner] at hh

private theorem mixed_ne_zero : epsilon * eta ≠ 0 := by
  rw [epsilon, eta, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
  intro h
  exact inner_ne_zero (congrArg (fun x : R ↦ x.snd) h)

private def point {A : Type} [CommRing A] (a : A) (ha : a * a = 0) : D A :=
  (firstOrderInfinitesimals.lift (T := T) (↾fun _ ↦ a)
    (ConcreteCategory.hom_ext _ _ (fun _ ↦ ha))) PUnit.unit

private theorem point_read {A : Type} [CommRing A] (a : A) (ha : a * a = 0) :
    ι A (point a ha) = a :=
  congrArg (fun f : T ⟶ A ↦ f PUnit.unit) (firstOrderInfinitesimals.lift_ι _ _)

private theorem product_sq (x : R) (y : S) (hx : x * x = 0) (hy : y * y = 0) :
    ((x, y) : P) * (x, y) = 0 := Prod.ext hx hy

private def x : D P := point (epsilon, (0 : S)) (product_sq _ _ epsilon_sq (zero_mul 0))
private def y : D P := point (eta, inner) (product_sq _ _ eta_sq inner_sq)
private def factorPair : D R ⊗ D S := (point epsilon epsilon_sq, point inner inner_sq)

private theorem forward_left (z : D P) : ι R ((comparison.hom z).1) = (ι P z).1 :=
  congrArg (fun f : D P ⟶ R ↦ f z)
    ((productDiskIso_hom_fst_assoc left right (tensorProductIsBinaryProduct R S) (ι R)).trans
      (map_ι left))

private theorem forward_right (z : D P) : ι S ((comparison.hom z).2) = (ι P z).2 :=
  congrArg (fun f : D P ⟶ S ↦ f z)
    ((productDiskIso_hom_snd_assoc left right (tensorProductIsBinaryProduct R S) (ι S)).trans
      (map_ι right))

example : ι R ((comparison.hom y).1) = eta ∧ ι S ((comparison.hom y).2) = inner := by
  have hy : ι P y = (eta, inner) := point_read _ _
  exact ⟨(forward_left y).trans (congrArg Prod.fst hy),
    (forward_right y).trans (congrArg Prod.snd hy)⟩

example : ι P (comparison.inv factorPair) = (epsilon, inner) := by
  apply Prod.ext
  · exact (congrArg (fun f : D R ⊗ D S ⟶ R ↦ f factorPair)
      (productDiskIso_inv_ι_fst left right (tensorProductIsBinaryProduct R S))).trans
      (point_read epsilon epsilon_sq)
  · exact (congrArg (fun f : D R ⊗ D S ⟶ S ↦ f factorPair)
      (productDiskIso_inv_ι_snd left right (tensorProductIsBinaryProduct R S))).trans
      (point_read inner inner_sq)

example : comparison.inv (comparison.hom y) = y :=
  congrArg (fun f : D P ⟶ D P ↦ f y) comparison.hom_inv_id

example : comparison.hom (comparison.inv factorPair) = factorPair :=
  congrArg (fun f : D R ⊗ D S ⟶ D R ⊗ D S ↦ f factorPair) comparison.inv_hom_id

private theorem source_mixed : ι P (multiply P (x, y)) = (epsilon * eta, 0) := by
  have hx : ι P x = (epsilon, 0) := point_read _ _
  have hy : ι P y = (eta, inner) := point_read _ _
  have h := congrArg (fun f : D P ⊗ D P ⟶ P ↦ f (x, y)) (multiply_ι P)
  exact h.trans ((congrArg₂ (· * ·) hx hy).trans (Prod.ext rfl (zero_mul inner)))

example : ι R ((comparison.hom (multiply P (x, y))).1) = epsilon * eta :=
  (forward_left _).trans (congrArg Prod.fst source_mixed)

example : ι R ((comparison.hom (multiply P (x, y))).1) ≠ 0 := by
  rw [forward_left, source_mixed]
  exact mixed_ne_zero

private abbrev F := D R ⊗ D S
private def componentMultiply : F ⊗ F ⟶ F :=
  CartesianMonoidalCategory.lift
    ((fst (D R) (D S) ⊗ₘ fst (D R) (D S)) ≫ multiply R)
    ((snd (D R) (D S) ⊗ₘ snd (D R) (D S)) ≫ multiply S)

example : comparison.hom (multiply P (x, y)) =
    componentMultiply (comparison.hom x, comparison.hom y) :=
  congrArg (fun f : D P ⊗ D P ⟶ F ↦ f (x, y))
    (multiply_productDiskIso_hom left right (tensorProductIsBinaryProduct R S))

example : ι R ((componentMultiply (comparison.hom x, comparison.hom y)).1) =
    epsilon * eta := by
  have hx : ι P x = (epsilon, 0) := point_read _ _
  have hy : ι P y = (eta, inner) := point_read _ _
  have h := congrArg (fun f : D R ⊗ D R ⟶ R ↦ f ((comparison.hom x).1, (comparison.hom y).1))
    (multiply_ι R)
  exact h.trans (congrArg₂ (· * ·)
    ((forward_left x).trans (congrArg Prod.fst hx))
    ((forward_left y).trans (congrArg Prod.fst hy)))

end SquareZeroProductRingTest
