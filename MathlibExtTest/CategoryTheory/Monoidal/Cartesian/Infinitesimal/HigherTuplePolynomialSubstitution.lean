/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTuplePolynomialSubstitution
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
The substitution `(X₀ + X₀ * X₁, X₁)` on the order-two tuple `(3,6)` over `ZMod 27`
changes the first coordinate to `21`. The quadratic term reads `18`, and the new tuple
still satisfies the cubic word with labels `(0,1,1)`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTuplePolynomialSubstitutionTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 27
private abbrev T := 𝟙_ Type
private abbrev D := higherInfinitesimalsTuple R 2 2
private abbrev Pol := MvPolynomial (Fin 2) (T ⟶ R)

private def value (i : Fin 2) : R := if i = 0 then 3 else 6
private def entry (i : Fin 2) : T ⟶ R := ↾fun _ ↦ value i

private theorem inputWords (word : Fin 3 → Fin 2) : (∏ j, entry (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro stage
  rw [Fin.prod_univ_three]
  exact (by decide : ∀ i j k : Fin 2, value i * value j * value k = 0) (word 0) (word 1) (word 2)

private def input : T ⟶ D := higherInfinitesimalsTuple.lift R 2 2 entry inputWords

private def evaluation : (T ⟶ R) →+* R where
  toFun f := f PUnit.unit
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def read (x : T ⟶ D) (i : Fin 2) : R := evaluation (x ≫ coord R 2 2 i)

private theorem read_input (i : Fin 2) : read input i = value i :=
  congrArg evaluation (higherInfinitesimalsTuple.lift_coord R 2 2 entry inputWords i)

private def quadratic : Pol := MvPolynomial.X 0 * MvPolynomial.X 1
private def polynomials (j : Fin 2) : Pol :=
  if j = 0 then MvPolynomial.X 0 + quadratic else MvPolynomial.X 1

private theorem pointed (j : Fin 2) : MvPolynomial.constantCoeff (polynomials j) = 0 := by
  unfold polynomials
  split <;> simp [quadratic]

private def output : T ⟶ D := pointedPolynomialSubstitution R 2 polynomials pointed input

private theorem read_poly (j : Fin 2) : read output j =
    evaluation (MvPolynomial.aeval (fun i ↦ input ≫ coord R 2 2 i) (polynomials j)) :=
  congrArg evaluation (pointedPolynomialSubstitution_coord R 2 polynomials pointed input j)

example : evaluation (MvPolynomial.aeval (fun i ↦ input ≫ coord R 2 2 i) quadratic) = 18 := by
  rw [quadratic, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_mul]
  change read input 0 * read input 1 = 18
  rw [read_input, read_input]
  decide

private theorem first_read : read output 0 = 21 := by
  rw [read_poly]
  change evaluation (MvPolynomial.aeval (fun i ↦ input ≫ coord R 2 2 i)
    (MvPolynomial.X 0 + quadratic)) = 21
  simp only [quadratic, map_add, map_mul, MvPolynomial.aeval_X]
  change read input 0 + read input 0 * read input 1 = 21
  rw [read_input, read_input]
  decide

example : read output 0 ≠ read input 0 := by
  rw [first_read, read_input]
  decide

example : read output 1 = 6 := by
  rw [read_poly]
  change evaluation (MvPolynomial.aeval (fun i ↦ input ≫ coord R 2 2 i)
    (MvPolynomial.X 1 : Pol)) = 6
  rw [MvPolynomial.aeval_X]
  change read input 1 = 6
  exact read_input 1

example : read output 0 * read output 1 * read output 1 = 0 := by
  let word : Fin 3 → Fin 2 := ![0, 1, 1]
  have h := congrArg evaluation (prod_coord R 2 2 output word)
  rw [map_prod, map_zero, Fin.prod_univ_three] at h
  exact h

end HigherTuplePolynomialSubstitutionTest
