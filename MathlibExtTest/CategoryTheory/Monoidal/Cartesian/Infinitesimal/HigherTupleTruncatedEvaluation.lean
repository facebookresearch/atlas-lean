/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleTruncatedEvaluation
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
On the order-two tuple `(3,6)` over `ZMod 27`, adding `X²Y` to `X` does not change the residue
or its value. Adding `XY` changes the value from `3` to `21`.
-/

noncomputable section

open CategoryTheory MonoidalCategory higherInfinitesimalsTuple
open MvPolynomial (X aeval constantCoeff)
open scoped CommRingObj RingObj

namespace HigherTupleTruncatedEvaluationTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 27
private abbrev T := 𝟙_ Type
private abbrev D := higherInfinitesimalsTuple R 2 2
private abbrev Pol := MvPolynomial (Fin 2) (T ⟶ R)
private abbrev variableIdeal := MvPolynomial.idealOfVars (Fin 2) (T ⟶ R)
private abbrev residue := Ideal.Quotient.mkₐ (T ⟶ R) (variableIdeal ^ 3)

private def value (i : Fin 2) : R := if i = 0 then 3 else 6
private def entry (i : Fin 2) : T ⟶ R := ↾fun _ ↦ value i

private theorem words (word : Fin 3 → Fin 2) : (∏ j, entry (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro stage
  rw [Fin.prod_univ_three]
  exact (by decide : ∀ i j k : Fin 2, value i * value j * value k = 0) (word 0) (word 1) (word 2)

private def input : T ⟶ D := higherInfinitesimalsTuple.lift R 2 2 entry words

private def atUnit : (T ⟶ R) →+* R where
  toFun f := f PUnit.unit
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def read (x : T ⟶ D) (i : Fin 2) : R := atUnit (x ≫ coord R 2 2 i)
private theorem input_read (i : Fin 2) : read input i = value i :=
  congrArg atUnit (higherInfinitesimalsTuple.lift_coord R 2 2 entry words i)

private def cubic : Pol := X 0 ^ 2 * X 1
private def quadratic : Pol := X 0 * X 1

private theorem cubic_residue : residue cubic = 0 := by
  change Ideal.Quotient.mk (variableIdeal ^ 3) cubic = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have hx : (X 0 : Pol) ∈ variableIdeal := Ideal.subset_span ⟨0, rfl⟩
  have hy : (X 1 : Pol) ∈ variableIdeal := Ideal.subset_span ⟨1, rfl⟩
  have h := Ideal.mul_mem_mul (Ideal.pow_mem_pow hx 2) hy
  rwa [← pow_succ] at h

private theorem same_residue : residue (X 0 + cubic) = residue (X 0) := by
  rw [map_add, cubic_residue, add_zero]

private def readResidue (p : Pol) : R := atUnit (truncatedEvaluation R 2 input (residue p))

private theorem linear_read : readResidue (X 0) = 3 := by
  rw [readResidue, truncatedEvaluation_X]
  exact input_read 0

private theorem cubic_read : readResidue (X 0 + cubic) = 3 := by
  unfold readResidue
  rw [truncatedEvaluation_mk]
  simp only [cubic, map_add, map_mul, map_pow, MvPolynomial.aeval_X]
  change read input 0 + read input 0 ^ 2 * read input 1 = 3
  rw [input_read, input_read]
  decide

private theorem quadratic_read : readResidue (X 0 + quadratic) = 21 := by
  unfold readResidue
  rw [truncatedEvaluation_mk]
  simp only [quadratic, map_add, map_mul, MvPolynomial.aeval_X]
  change read input 0 + read input 0 * read input 1 = 21
  rw [input_read, input_read]
  decide

example : residue (X 0 + quadratic) ≠ residue (X 0) := by
  intro h
  have h' := congrArg (fun z ↦ atUnit (truncatedEvaluation R 2 input z)) h
  change readResidue (X 0 + quadratic) = readResidue (X 0) at h'
  rw [quadratic_read, linear_read] at h'
  exact (by decide : (21 : R) ≠ 3) h'

private def withTerm (p : Pol) (j : Fin 2) : Pol := if j = 0 then X 0 + p else X 1

private theorem pointed (p : Pol) (hp : constantCoeff p = 0) (j : Fin 2) :
    constantCoeff (withTerm p j) = 0 := by
  unfold withTerm
  split <;> simp [hp]

private abbrev cubicTuple := pointedPolynomialSubstitution R 2 (withTerm cubic)
  (pointed cubic (by simp [cubic])) input
private abbrev quadraticTuple := pointedPolynomialSubstitution R 2 (withTerm quadratic)
  (pointed quadratic (by simp [quadratic])) input
private abbrev linearTuple := pointedPolynomialSubstitution R 2 (X : Fin 2 → Pol)
  (fun _ ↦ by simp) input

example : cubicTuple = linearTuple := by
  apply pointedPolynomialSubstitution_congr_residue
  intro j
  fin_cases j
  · exact same_residue
  · rfl

example : read linearTuple 0 = 3 ∧ read cubicTuple 0 = 3 ∧ read quadraticTuple 0 = 21 := by
  constructor
  · unfold read linearTuple
    rw [pointedPolynomialSubstitution_coord_residue]
    exact linear_read
  · constructor
    · unfold read cubicTuple
      rw [pointedPolynomialSubstitution_coord_residue]
      exact cubic_read
    · unfold read quadraticTuple
      rw [pointedPolynomialSubstitution_coord_residue]
      exact quadratic_read

end HigherTupleTruncatedEvaluationTest
