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
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.FinCases

/-!
The product of the two variable residues in the order-two truncated polynomial algebra
is square-zero. Sending the order-one generator to that product gives a relative
spectrum map whose coordinate is the mixed quadratic product. Two Boolean-stage
inputs over `ℤ/27ℤ` have vanishing cubic words but different nonzero mixed products.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace WeilSpectrumMixedGeneratorMapTest

open WeilSpectrum
attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := TruncatedPolynomial ℤ 1 1
private abbrev B := TruncatedPolynomial ℤ 2 2
private abbrev X := truncatedPolynomialX ℤ 1 1 0
private abbrev Y := truncatedPolynomialX ℤ 2 2

private theorem mixedCondition (word : Fin (1 + 1) → Fin 1) :
    (∏ i, (fun _ : Fin 1 ↦ Y 0 * Y 1) (word i)) = 0 := by
  rw [Fin.prod_univ_two]
  have h := prod_X_mem (k := ℤ) (order := 2) ![(0 : Fin 2), 1, 0]
  rw [Fin.prod_univ_succ, Fin.prod_univ_two] at h
  let π : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] B :=
    Ideal.Quotient.mkₐ ℤ (MvPolynomial.idealOfVars (Fin 2) ℤ ^ (2 + 1))
  have cubic : Y 0 * (Y 1 * Y 0) = 0 := by
    change π (MvPolynomial.X 0) * (π (MvPolynomial.X 1) * π (MvPolynomial.X 0)) = 0
    have hz : π (MvPolynomial.X 0 * (MvPolynomial.X 1 * MvPolynomial.X 0)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr h
    simpa only [map_mul] using hz
  calc
    (Y 0 * Y 1) * (Y 0 * Y 1) = (Y 0 * (Y 1 * Y 0)) * Y 1 := by simp only [mul_assoc]
    _ = 0 := by rw [cubic, zero_mul]

private def mixedSubstitution : A →ₐ[ℤ] B :=
  quotientEval (order := 1) (fun _ : Fin 1 ↦ Y 0 * Y 1) mixedCondition

private theorem mixedSubstitution_X : mixedSubstitution X = Y 0 * Y 1 := quotientEval_X _ _ _

private abbrev R := ZMod 27
private abbrev scalars := Int.castRingHom (𝟙_ (Type 0) ⟶ R)
private abbrev P := higherInfinitesimalsTuple (C := Type) R 2 2
private abbrev L := higherInfinitesimalsTuple (C := Type) R 1 1
private abbrev pairRep := truncatedPolynomialRepresentableBy scalars 2 2
private abbrev lineRep := truncatedPolynomialRepresentableBy scalars 1 1
private abbrev pairCoord := higherInfinitesimalsTuple.coord (C := Type) R 2 2
private abbrev lineCoord := higherInfinitesimalsTuple.coord (C := Type) R 1 1 0
private abbrev diskMap : P ⟶ L := WeilSpectrum.map pairRep lineRep mixedSubstitution

private def entry (b : Bool) : Fin 2 → R := if b then ![3, 3] else ![3, 6]
private def value (i : Fin 2) : Bool ⟶ R := ↾fun b ↦ entry b i

private theorem cubic_zero (b : Bool) (i j k : Fin 2) :
    entry b i * (entry b j * entry b k) = 0 := by
  cases b <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

private theorem words_zero (word : Fin (2 + 1) → Fin 2) :
    (∏ i, value (word i)) = 0 := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_two]
  apply ConcreteCategory.hom_ext
  intro b
  exact cubic_zero b _ _ _

private def input : Bool ⟶ P := higherInfinitesimalsTuple.lift R 2 2 value words_zero

private theorem input_coord (i : Fin 2) : input ≫ pairCoord i = value i :=
  higherInfinitesimalsTuple.lift_coord R 2 2 value words_zero i

private theorem actual_coordinate : (input ≫ diskMap) ≫ lineCoord =
    (input ≫ pairCoord 0) * (input ≫ pairCoord 1) := by
  let := PolynomialLocus.scalarAlgebra R scalars Bool
  rw [← truncatedPolynomial_homEquiv_X scalars 1 1 (input ≫ diskMap) 0, homEquiv_comp_map]
  change (pairRep.homEquiv input : PointHom scalars B Bool) (mixedSubstitution X) = _
  rw [mixedSubstitution_X, map_mul, truncatedPolynomial_homEquiv_X, truncatedPolynomial_homEquiv_X]

example : (((input ≫ diskMap) ≫ lineCoord) false, ((input ≫ diskMap) ≫ lineCoord) true) =
    (18, 9) := by
  rw [actual_coordinate, input_coord, input_coord]
  change ((3 : R) * 6, (3 : R) * 3) = _
  decide

example : ((input ≫ diskMap) ≫ lineCoord) * ((input ≫ diskMap) ≫ lineCoord) = 0 := by
  have h := higherInfinitesimalsTuple.prod_coord R 1 1 (input ≫ diskMap) (fun _ ↦ 0)
  change (∏ _ : Fin 2, (input ≫ diskMap) ≫ lineCoord) = 0 at h
  rwa [Fin.prod_univ_two] at h

end WeilSpectrumMixedGeneratorMapTest
