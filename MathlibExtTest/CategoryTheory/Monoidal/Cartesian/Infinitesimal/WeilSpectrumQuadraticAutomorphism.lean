/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumTruncatedPolynomial
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.Ring

/-!
The substitutions `X ↦ X + X²` and `X ↦ X − X²` are inverse algebra maps in the
order-two, one-variable truncation. Their original relative spectrum maps are
read separately on the cube-zero values `3` and `6` in `ℤ/27ℤ`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace WeilSpectrumQuadraticAutomorphismTest

open WeilSpectrum
attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := TruncatedPolynomial ℤ 2 1
private abbrev X := truncatedPolynomialX ℤ 2 1 0

private theorem cube : X ^ 3 = 0 := by
  have hp := prod_X_mem (k := ℤ) (order := 2) (fun _ : Fin (2 + 1) ↦ (0 : Fin 1))
  rw [Fin.prod_univ_three] at hp
  let π : MvPolynomial (Fin 1) ℤ →ₐ[ℤ] A :=
    Ideal.Quotient.mkₐ ℤ (MvPolynomial.idealOfVars (Fin 1) ℤ ^ (2 + 1))
  have hz : π (MvPolynomial.X 0 * MvPolynomial.X 0 * MvPolynomial.X 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hp
  change π (MvPolynomial.X 0) ^ (2 + 1) = 0
  rw [pow_succ, pow_two]
  simpa only [map_mul] using hz

private theorem perturbed_square (t : A) : (X + t * X ^ 2) ^ 2 = X ^ 2 := by
  calc
    _ = X ^ 2 + (2 * t + t ^ 2 * X) * X ^ 3 := by ring
    _ = _ := by rw [cube, mul_zero, add_zero]

private theorem cubic_words (t : A) (word : Fin (2 + 1) → Fin 1) :
    (∏ i, (fun _ : Fin 1 ↦ X + t * X ^ 2) (word i)) = 0 := by
  rw [Fin.prod_univ_three]
  calc
    _ = (X + t * X ^ 2) ^ 2 * (X + t * X ^ 2) :=
      congrArg (fun z : A ↦ z * (X + t * X ^ 2)) (pow_two (X + t * X ^ 2)).symm
    _ = X ^ 2 * (X + t * X ^ 2) := by rw [perturbed_square]
    _ = (1 + t * X) * X ^ 3 := by ring
    _ = 0 := by rw [cube, mul_zero]

private def substitute (t : A) : A →ₐ[ℤ] A :=
  quotientEval (order := 2) (fun _ : Fin 1 ↦ X + t * X ^ 2) (cubic_words t)

private theorem substitute_X (t : A) : substitute t X = X + t * X ^ 2 := quotientEval_X _ _ _

private abbrev plus := substitute 1
private abbrev minus := substitute (-1)

private theorem plus_X : plus X = X + X ^ 2 := by
  rw [substitute_X, one_mul]

private theorem minus_X : minus X = X - X ^ 2 := by
  rw [substitute_X]
  exact (congrArg (X + ·) (neg_one_mul (X ^ 2))).trans (sub_eq_add_neg _ _).symm

private theorem substitute_square (t : A) : (substitute t X) ^ 2 = X ^ 2 :=
  (congrArg (· ^ 2) (substitute_X t)).trans (perturbed_square t)

example : plus.comp minus = AlgHom.id ℤ A := by
  apply algHom_ext_X
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change plus (minus X) = X
  rw [minus_X, map_sub, map_pow, substitute_square, plus_X, add_sub_cancel_right]

example : minus.comp plus = AlgHom.id ℤ A := by
  apply algHom_ext_X
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change minus (plus X) = X
  rw [plus_X, map_add, map_pow, substitute_square, minus_X, sub_add_cancel]

private abbrev R := ZMod 27
private abbrev U := 𝟙_ (Type 0)
private abbrev D := higherInfinitesimalsTuple (C := Type) R 2 1
private abbrev coord := higherInfinitesimalsTuple.coord (C := Type) R 2 1 0
private abbrev scalars := Int.castRingHom (U ⟶ R)
private abbrev rep := truncatedPolynomialRepresentableBy scalars 2 1
private abbrev plusMap : D ⟶ D := WeilSpectrum.map rep rep plus
private abbrev minusMap : D ⟶ D := WeilSpectrum.map rep rep minus

private def value (r : R) (_ : Fin 1) : U ⟶ R := ↾fun _ ↦ r

private theorem words_zero (r : R) (h : r * r * r = 0) (word : Fin (2 + 1) → Fin 1) :
    (∏ i, value r (word i)) = 0 := by
  rw [Fin.prod_univ_three]
  exact ConcreteCategory.hom_ext _ _ fun _ ↦ h

private def point (r : R) (h : r * r * r = 0) : U ⟶ D :=
  higherInfinitesimalsTuple.lift R 2 1 (value r) (words_zero r h)

private theorem point_coord (r : R) (h : r * r * r = 0) : point r h ≫ coord = value r 0 :=
  higherInfinitesimalsTuple.lift_coord R 2 1 _ _ 0

private theorem plus_coord (z : U ⟶ D) : (z ≫ plusMap) ≫ coord =
    (z ≫ coord) + (z ≫ coord) ^ 2 := by
  let := PolynomialLocus.scalarAlgebra R scalars U
  rw [← truncatedPolynomial_homEquiv_X scalars 2 1 (z ≫ plusMap) 0, homEquiv_comp_map]
  change (rep.homEquiv z : PointHom scalars A U) (plus X) = _
  rw [plus_X, map_add, map_pow, truncatedPolynomial_homEquiv_X]

private theorem minus_coord (z : U ⟶ D) : (z ≫ minusMap) ≫ coord =
    (z ≫ coord) - (z ≫ coord) ^ 2 := by
  let := PolynomialLocus.scalarAlgebra R scalars U
  rw [← truncatedPolynomial_homEquiv_X scalars 2 1 (z ≫ minusMap) 0, homEquiv_comp_map]
  change (rep.homEquiv z : PointHom scalars A U) (minus X) = _
  rw [minus_X, map_sub, map_pow, truncatedPolynomial_homEquiv_X]

private abbrev plusInput : U ⟶ D := point 3 (by decide)
private abbrev minusInput : U ⟶ D := point 6 (by decide)

private theorem plus_read : ((plusInput ≫ plusMap) ≫ coord) PUnit.unit = 12 := by
  rw [plus_coord, point_coord]
  change (3 : R) + 3 ^ 2 = 12
  decide

example : ((minusInput ≫ minusMap) ≫ coord) PUnit.unit = 24 := by
  rw [minus_coord, point_coord]
  change (6 : R) - 6 ^ 2 = 24
  decide

example : plusMap ≠ 𝟙 D := by
  intro h
  have h' := congrArg (fun f : D ⟶ D ↦ ((plusInput ≫ f) ≫ coord) PUnit.unit) h
  change ((plusInput ≫ plusMap) ≫ coord) PUnit.unit =
    ((plusInput ≫ 𝟙 D) ≫ coord) PUnit.unit at h'
  rw [plus_read, Category.comp_id, point_coord] at h'
  exact (by decide : (12 : R) ≠ 3) h'

end WeilSpectrumQuadraticAutomorphismTest
