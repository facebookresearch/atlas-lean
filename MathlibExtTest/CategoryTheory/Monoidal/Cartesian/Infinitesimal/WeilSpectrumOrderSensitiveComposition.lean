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
Doubling and adding the square of the generator give two substitutions of the
order-two, one-variable truncated algebra. Their induced spectrum maps have
order-sensitive composites, detected by the cube-zero values `3` and `6` in
`ℤ/27ℤ`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace WeilSpectrumOrderSensitiveCompositionTest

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

private theorem cubic_words (s t : A) (word : Fin (2 + 1) → Fin 1) :
    (∏ i, (fun _ : Fin 1 ↦ s * X + t * X ^ 2) (word i)) = 0 := by
  rw [Fin.prod_univ_three]
  calc
    _ = (s + t * X) ^ 3 * X ^ 3 := by
      change (s * X + t * X ^ 2) * (s * X + t * X ^ 2) * (s * X + t * X ^ 2) = _
      ring
    _ = 0 := by rw [cube, mul_zero]

private def substitute (s t : A) : A →ₐ[ℤ] A :=
  quotientEval (order := 2) (fun _ : Fin 1 ↦ s * X + t * X ^ 2) (cubic_words s t)

private theorem substitute_X (s t : A) :
    substitute s t X = s * X + t * X ^ 2 := quotientEval_X _ _ _

private abbrev scale := substitute 2 0
private abbrev bend := substitute 1 1

private theorem scale_X : scale X = 2 * X := by
  rw [substitute_X, zero_mul, add_zero]

private theorem bend_X : bend X = X + X ^ 2 := by
  simp only [substitute_X, one_mul]

private theorem scale_comp_bend_X : (scale.comp bend) X = 2 * X + (2 * X) ^ 2 := by
  rw [AlgHom.comp_apply, bend_X, map_add, map_pow, scale_X]

private theorem bend_comp_scale_X : (bend.comp scale) X = 2 * (X + X ^ 2) := by
  rw [AlgHom.comp_apply, scale_X, map_mul, map_ofNat, bend_X]

private abbrev R := ZMod 27
private abbrev U := 𝟙_ (Type 0)
private abbrev D := higherInfinitesimalsTuple (C := Type) R 2 1
private abbrev coord := higherInfinitesimalsTuple.coord (C := Type) R 2 1 0
private abbrev scalars := Int.castRingHom (U ⟶ R)
private abbrev rep := truncatedPolynomialRepresentableBy scalars 2 1

private abbrev scaleMap : D ⟶ D := WeilSpectrum.map rep rep scale
private abbrev bendMap : D ⟶ D := WeilSpectrum.map rep rep bend
private abbrev scaleThenBend : D ⟶ D := WeilSpectrum.map rep rep (scale.comp bend)
private abbrev bendThenScale : D ⟶ D := WeilSpectrum.map rep rep (bend.comp scale)

private def value (r : R) (_ : Fin 1) : U ⟶ R := ↾fun _ ↦ r

private theorem words_zero (r : R) (h : r * r * r = 0) (word : Fin (2 + 1) → Fin 1) :
    (∏ i, value r (word i)) = 0 := by
  rw [Fin.prod_univ_three]
  exact ConcreteCategory.hom_ext _ _ fun _ ↦ h

private def point (r : R) (h : r * r * r = 0) : U ⟶ D :=
  higherInfinitesimalsTuple.lift R 2 1 (value r) (words_zero r h)

private def read (p : U ⟶ D) : R := (p ≫ coord) PUnit.unit

private theorem read_point (r : R) (h : r * r * r = 0) : read (point r h) = r :=
  ConcreteCategory.congr_hom (higherInfinitesimalsTuple.lift_coord R 2 1 _ _ 0) PUnit.unit

private abbrev inputThree : U ⟶ D := point 3 (by decide)
private abbrev inputSix : U ⟶ D := point 6 (by decide)

private def evaluate : (U ⟶ R) →+* R where
  toFun z := z PUnit.unit
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def evaluatePoint (p : U ⟶ D) : A →+* R := by
  let := PolynomialLocus.scalarAlgebra R scalars U
  exact evaluate.comp (rep.homEquiv p : PointHom scalars A U).toRingHom

private theorem evaluate_X (p : U ⟶ D) : evaluatePoint p X = read p :=
  ConcreteCategory.congr_hom (truncatedPolynomial_homEquiv_X scalars 2 1 p 0) PUnit.unit

private theorem read_map (p : U ⟶ D) (u : A →ₐ[ℤ] A) :
    read (p ≫ WeilSpectrum.map rep rep u) = evaluatePoint p (u X) := by
  let := PolynomialLocus.scalarAlgebra R scalars U
  rw [← evaluate_X]
  change ((rep.homEquiv (p ≫ WeilSpectrum.map rep rep u) : PointHom scalars A U) X) PUnit.unit = _
  rw [homEquiv_comp_map]
  rfl

private theorem read_scale (p : U ⟶ D) : read (p ≫ scaleMap) = 2 * read p := by
  rw [read_map, scale_X, map_mul, map_ofNat, evaluate_X]

private theorem read_bend (p : U ⟶ D) : read (p ≫ bendMap) = read p + (read p) ^ 2 := by
  rw [read_map, bend_X, map_add, map_pow, evaluate_X]

/-- Read the successive maps with doubling first. -/
example : (read ((inputThree ≫ scaleMap) ≫ bendMap),
    read ((inputSix ≫ scaleMap) ≫ bendMap)) = (15, 21) := by
  simp only [read_bend, read_scale, read_point]
  decide

/-- Read the map of the actual composite substitution with the same orientation. -/
example : (read (inputThree ≫ scaleThenBend), read (inputSix ≫ scaleThenBend)) = (15, 21) := by
  simp only [scaleThenBend, read_map, scale_comp_bend_X, map_add, map_pow, map_mul, map_ofNat,
    evaluate_X, read_point]
  decide

/-- Read the successive maps with the quadratic substitution first. -/
example : (read ((inputThree ≫ bendMap) ≫ scaleMap),
    read ((inputSix ≫ bendMap) ≫ scaleMap)) = (24, 3) := by
  simp only [read_scale, read_bend, read_point]
  decide

/-- Read the map of the reversed composite independently. -/
example : (read (inputThree ≫ bendThenScale), read (inputSix ≫ bendThenScale)) = (24, 3) := by
  simp only [bendThenScale, read_map, bend_comp_scale_X, map_mul, map_ofNat, map_add, map_pow,
    evaluate_X, read_point]
  decide

example : scaleMap ≫ bendMap = scaleThenBend := WeilSpectrum.map_comp rep rep rep scale bend
example : bendMap ≫ scaleMap = bendThenScale := WeilSpectrum.map_comp rep rep rep bend scale

end WeilSpectrumOrderSensitiveCompositionTest
