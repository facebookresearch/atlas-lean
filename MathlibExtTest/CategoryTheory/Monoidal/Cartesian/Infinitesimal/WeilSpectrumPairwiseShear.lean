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
meta import Mathlib.Tactic.FinCases

/-!
The full degree-two variable ideal allows both the shear and its inverse to descend.
Read their opposite spectrum maps on independently supplied rank-two points.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumPairwiseShear

open WeilSpectrum
attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := TruncatedPolynomial ℤ 1 2
private abbrev gen := truncatedPolynomialX ℤ 1 2

private theorem gen_mul (i j : Fin 2) : gen i * gen j = 0 := by
  have h := prod_X_mem (k := ℤ) (order := 1) ![i, j]
  rw [Fin.prod_univ_two] at h
  let q := Ideal.Quotient.mkₐ ℤ (MvPolynomial.idealOfVars (Fin 2) ℤ ^ 2)
  change q (MvPolynomial.X i) * q (MvPolynomial.X j) = 0
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr h

private def plusImage : Fin 2 → A := ![gen 0 + gen 1, gen 1]
private def minusImage : Fin 2 → A := ![gen 0 - gen 1, gen 1]

private theorem plus_words (w : Fin 2 → Fin 2) : (∏ i, plusImage (w i)) = 0 := by
  rw [Fin.prod_univ_two]
  suffices ∀ a b, plusImage a * plusImage b = 0 from this (w 0) (w 1)
  intro a b
  fin_cases a <;> fin_cases b <;> simp [plusImage, mul_add, add_mul, gen_mul]

private theorem minus_words (w : Fin 2 → Fin 2) : (∏ i, minusImage (w i)) = 0 := by
  rw [Fin.prod_univ_two]
  suffices ∀ a b, minusImage a * minusImage b = 0 from this (w 0) (w 1)
  intro a b
  fin_cases a <;> fin_cases b <;> simp [minusImage, mul_sub, sub_mul, gen_mul]

private def shear : A →ₐ[ℤ] A := quotientEval (order := 1) plusImage plus_words
private def unshear : A →ₐ[ℤ] A := quotientEval (order := 1) minusImage minus_words

private theorem shear_zero : shear (gen 0) = gen 0 + gen 1 :=
  quotientEval_X plusImage plus_words 0
private theorem shear_one : shear (gen 1) = gen 1 := quotientEval_X plusImage plus_words 1
private theorem unshear_zero : unshear (gen 0) = gen 0 - gen 1 :=
  quotientEval_X minusImage minus_words 0
private theorem unshear_one : unshear (gen 1) = gen 1 := quotientEval_X minusImage minus_words 1

/-- The two separately descended substitutions are inverse on the original quotient. -/
example : shear.comp unshear = AlgHom.id ℤ A ∧ unshear.comp shear = AlgHom.id ℤ A := by
  constructor
  · apply algHom_ext_X
    intro i
    fin_cases i
    · change shear (unshear (gen 0)) = gen 0
      rw [unshear_zero, map_sub, shear_zero, shear_one, add_sub_cancel_right]
    · change shear (unshear (gen 1)) = gen 1
      rw [unshear_one, shear_one]
  · apply algHom_ext_X
    intro i
    fin_cases i
    · change unshear (shear (gen 0)) = gen 0
      rw [shear_zero, map_add, unshear_zero, unshear_one, sub_add_cancel]
    · change unshear (shear (gen 1)) = gen 1
      rw [shear_one, unshear_one]

private abbrev R := ZMod 81
private abbrev U := 𝟙_ (Type 0)
private abbrev scalars := Int.castRingHom (U ⟶ R)
private abbrev D := higherInfinitesimalsTuple (C := Type) R 1 2
private abbrev rep := truncatedPolynomialRepresentableBy scalars 1 2
private abbrev coordinate (i : Fin 2) := higherInfinitesimalsTuple.coord R 1 2 i
private abbrev shearMap : D ⟶ D := WeilSpectrum.map rep rep shear
private abbrev unshearMap : D ⟶ D := WeilSpectrum.map rep rep unshear

private def firstValues : Fin 2 → R := ![9, 18]
private def secondValues : Fin 2 → R := ![45, 9]
private def entry (values : Fin 2 → R) (i : Fin 2) : U ⟶ R := ↾fun _ ↦ values i

private def point (values : Fin 2 → R) (h : ∀ a b, values a * values b = 0) : U ⟶ D :=
  higherInfinitesimalsTuple.lift R 1 2 (entry values) (by
    intro word
    rw [Fin.prod_univ_two]
    exact ConcreteCategory.hom_ext _ _ fun _ ↦ h (word 0) (word 1))

private abbrev first := point firstValues (by decide)
private abbrev second := point secondValues (by decide)
private def read (p : U ⟶ D) (i : Fin 2) : R := (p ≫ coordinate i) PUnit.unit

private theorem read_point (v : Fin 2 → R) (h : ∀ a b, v a * v b = 0) (i : Fin 2) :
    read (point v h) i = v i :=
  ConcreteCategory.congr_hom (higherInfinitesimalsTuple.lift_coord R 1 2 _ _ i) PUnit.unit

private theorem read_spectrum (f : A →ₐ[ℤ] A) (p : U ⟶ D) (i : Fin 2) :
    read (p ≫ WeilSpectrum.map rep rep f) i = ((rep.homEquiv p) (f (gen i))) PUnit.unit := by
  let := PolynomialLocus.scalarAlgebra R scalars U
  unfold read
  rw [← truncatedPolynomial_homEquiv_X scalars 1 2 (p ≫ WeilSpectrum.map rep rep f) i,
    homEquiv_comp_map]
  rfl

private theorem read_classified (p : U ⟶ D) (i : Fin 2) :
    (rep.homEquiv p : PointHom scalars A U) (gen i) PUnit.unit = read p i :=
  ConcreteCategory.congr_hom (truncatedPolynomial_homEquiv_X scalars 1 2 p i) PUnit.unit

/-- Pull back the first supplied point along the actual positive shear. -/
example : (read (first ≫ shearMap) 0, read (first ≫ shearMap) 1) = (27, 18) := by
  let := PolynomialLocus.scalarAlgebra R scalars U
  let q : PointHom scalars A U := rep.homEquiv first
  have hsum : q (gen 0 + gen 1) = q (gen 0) + q (gen 1) := map_add q _ _
  apply Prod.ext
  · calc
      _ = q (shear (gen 0)) PUnit.unit := read_spectrum shear first 0
      _ = q (gen 0 + gen 1) PUnit.unit := congrArg (fun a : A ↦ q a PUnit.unit) shear_zero
      _ = q (gen 0) PUnit.unit + q (gen 1) PUnit.unit :=
        ConcreteCategory.congr_hom hsum PUnit.unit
      _ = _ := by
        change (rep.homEquiv first) (gen 0) PUnit.unit +
          (rep.homEquiv first) (gen 1) PUnit.unit = _
        rw [read_classified, read_classified, read_point, read_point]
        decide
  · refine (read_spectrum shear first 1).trans ?_
    exact (congrArg (fun a : A ↦ q a PUnit.unit) shear_one).trans
      ((read_classified first 1).trans (read_point _ _ 1))

/-- Pull back a different point along the independently descended negative shear. -/
example : (read (second ≫ unshearMap) 0, read (second ≫ unshearMap) 1) = (36, 9) := by
  let := PolynomialLocus.scalarAlgebra R scalars U
  let q : PointHom scalars A U := rep.homEquiv second
  have hsub : q (gen 0 - gen 1) = q (gen 0) + -q (gen 1) :=
    (map_sub q _ _).trans (sub_eq_add_neg _ _)
  apply Prod.ext
  · calc
      _ = q (unshear (gen 0)) PUnit.unit := read_spectrum unshear second 0
      _ = q (gen 0 - gen 1) PUnit.unit := congrArg (fun a : A ↦ q a PUnit.unit) unshear_zero
      _ = q (gen 0) PUnit.unit - q (gen 1) PUnit.unit :=
        (ConcreteCategory.congr_hom hsub PUnit.unit).trans (sub_eq_add_neg _ _).symm
      _ = _ := by
        change (rep.homEquiv second) (gen 0) PUnit.unit -
          (rep.homEquiv second) (gen 1) PUnit.unit = _
        rw [read_classified, read_classified, read_point, read_point]
        decide
  · refine (read_spectrum unshear second 1).trans ?_
    exact (congrArg (fun a : A ↦ q a PUnit.unit) unshear_one).trans
      ((read_classified second 1).trans (read_point _ _ 1))

end MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumPairwiseShear
