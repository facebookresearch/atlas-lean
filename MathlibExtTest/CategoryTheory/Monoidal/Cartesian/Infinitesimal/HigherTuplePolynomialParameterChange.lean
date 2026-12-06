/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTuplePolynomialParameterChange
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
A quadratic coefficient on `Bool` is pulled back to `Fin 3`. The same order-two input is used
at every label; the differing readbacks come from the coefficient, not from the input tuple.
-/

noncomputable section

open CategoryTheory MonoidalCategory higherInfinitesimalsTuple
open MvPolynomial (X aeval constantCoeff)
open scoped CommRingObj RingObj

namespace HigherTuplePolynomialParameterChangeTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 27
private abbrev D := higherInfinitesimalsTuple R 2 2
private abbrev S := (Fin 3 : Type)
private abbrev T := (Bool : Type)
private abbrev Pol (A : Type) := MvPolynomial (Fin 2) (A ⟶ R)

private def restrict : S ⟶ T := ↾fun s ↦ decide (s = 0)
private def coefficient : T ⟶ R := ↾fun b ↦ if b then 1 else 2

private def entry (i : Fin 2) : T ⟶ R := ↾fun _ ↦ if i = 0 then 3 else 6
private theorem words (word : Fin 3 → Fin 2) : (∏ j, entry (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro b
  rw [Fin.prod_univ_three]
  have h : ∀ i j k : Fin 2, entry i b * entry j b * entry k b = 0 := by
    cases b <;> decide
  exact h (word 0) (word 1) (word 2)

private def input : T ⟶ D := higherInfinitesimalsTuple.lift R 2 2 entry words

private def polynomials (j : Fin 2) : Pol T :=
  if j = 0 then X 0 + MvPolynomial.C coefficient * (X 0 * X 1) else X 1

private theorem pointed (j : Fin 2) : constantCoeff (polynomials j) = 0 := by
  unfold polynomials
  split <;> simp

private abbrev coefficientRestriction : (T ⟶ R) →+* (S ⟶ R) :=
  ((yonedaCommRingObj R).map restrict.op).hom

private abbrev pulled (j : Fin 2) : Pol S :=
  MvPolynomial.map coefficientRestriction (polynomials j)

private theorem pulled_pointed (j : Fin 2) : constantCoeff (pulled j) = 0 := by
  simp only [pulled, MvPolynomial.constantCoeff_map, pointed, map_zero]

private abbrev original := pointedPolynomialSubstitution R 2 polynomials pointed input
private abbrev leftPath := restrict ≫ original
private abbrev rightPath :=
  pointedPolynomialSubstitution R 2 pulled pulled_pointed (restrict ≫ input)

example : leftPath = rightPath := comp_pointedPolynomialSubstitution R 2 restrict polynomials
  pointed input

private def evalAt {A : Type} (a : A) : (A ⟶ R) →+* R where
  toFun f := f a
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def read {A : Type} (x : A ⟶ D) (a : A) (i : Fin 2) : R :=
  evalAt a (x ≫ coord R 2 2 i)

private theorem input_coord (i : Fin 2) : input ≫ coord R 2 2 i = entry i :=
  higherInfinitesimalsTuple.lift_coord R 2 2 entry words i

private theorem original_coord : original ≫ coord R 2 2 0 =
    entry 0 + coefficient * (entry 0 * entry 1) := by
  rw [pointedPolynomialSubstitution_coord]
  change aeval (fun i ↦ input ≫ coord R 2 2 i)
    (X 0 + MvPolynomial.C coefficient * (X 0 * X 1)) = _
  simp only [map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, input_coord]

private theorem pulled_zero : pulled 0 =
    X 0 + MvPolynomial.C (restrict ≫ coefficient) * (X 0 * X 1) := by
  change MvPolynomial.map coefficientRestriction
    (X 0 + MvPolynomial.C coefficient * (X 0 * X 1)) = _
  simp only [map_add, map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
  rfl

private theorem restricted_coord : rightPath ≫ coord R 2 2 0 =
    (restrict ≫ entry 0) +
      (restrict ≫ coefficient) * ((restrict ≫ entry 0) * (restrict ≫ entry 1)) := by
  rw [pointedPolynomialSubstitution_coord, pulled_zero]
  simp only [map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, Category.assoc, input_coord]

example : (read leftPath 0 0, read leftPath 1 0) = (21, 12) := by
  unfold read leftPath
  rw [Category.assoc, original_coord]
  decide

example : (read rightPath 0 0, read rightPath 1 0) = (21, 12) := by
  unfold read
  rw [restricted_coord]
  decide

/-- Both quadratic contributions survive, with different values after restriction. -/
example :
    evalAt (0 : S) ((restrict ≫ coefficient) * ((restrict ≫ entry 0) * (restrict ≫ entry 1))) = 18 ∧
    evalAt (1 : S) ((restrict ≫ coefficient) * ((restrict ≫ entry 0) * (restrict ≫ entry 1))) =
      9 := by
  decide

end HigherTuplePolynomialParameterChangeTest
