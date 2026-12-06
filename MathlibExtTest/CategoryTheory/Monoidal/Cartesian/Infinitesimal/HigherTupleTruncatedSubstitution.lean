/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleTruncatedSubstitution
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Data.ZMod.Basic

/-!
At the order-two pair `(3,6)` over `ZMod 27`, substitute `(Y + XY, X)` and observe the
residue of `X + XY + XY²`. The substituted pair is `(24,3)`, the mixed quadratic
of the observation contributes `18`, and the cubic word contributes zero.
-/

noncomputable section

open CategoryTheory MonoidalCategory higherInfinitesimalsTuple
open MvPolynomial (X aeval bind₁ constantCoeff)
open scoped CommRingObj RingObj

namespace HigherTupleTruncatedSubstitutionTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 27
private abbrev T := 𝟙_ Type
private abbrev D := higherInfinitesimalsTuple R 2 2
private abbrev Pol := MvPolynomial (Fin 2) (T ⟶ R)
private abbrev J := MvPolynomial.idealOfVars (Fin 2) (T ⟶ R)
private abbrev residue := Ideal.Quotient.mkₐ (T ⟶ R) (J ^ 3)

private def value (i : Fin 2) : R := if i = 0 then 3 else 6
private def entry (i : Fin 2) : T ⟶ R := ↾fun _ ↦ value i

private theorem cubicWords (word : Fin 3 → Fin 2) : (∏ j, entry (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro stage
  rw [Fin.prod_univ_three]
  exact (by decide : ∀ a b c : Fin 2, value a * value b * value c = 0) (word 0) (word 1) (word 2)

private def input : T ⟶ D := higherInfinitesimalsTuple.lift R 2 2 entry cubicWords

private def atUnit : (T ⟶ R) →+* R where
  toFun f := f PUnit.unit
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def read (x : T ⟶ D) (i : Fin 2) : R := atUnit (x ≫ coord R 2 2 i)

private theorem input_read (i : Fin 2) : read input i = value i :=
  congrArg atUnit (higherInfinitesimalsTuple.lift_coord R 2 2 entry cubicWords i)

private def mixed : Pol := X 0 * X 1
private def cubic : Pol := X 0 * X 1 ^ 2

private def family (i : Fin 2) : Pol := if i = 0 then X 1 + mixed else X 0

private theorem pointed (i : Fin 2) : constantCoeff (family i) = 0 := by
  unfold family
  split <;> simp [mixed]

private def changed : T ⟶ D := pointedPolynomialSubstitution R 2 family pointed input
private abbrev pullback := MvPolynomial.truncatedBind 2 family pointed

private theorem pullback_mk (q : Pol) : pullback (residue q) = residue (bind₁ family q) :=
  AlgHom.congr_fun (MvPolynomial.truncatedBind_comp_mk 2 family pointed) q

private theorem changed_read_zero : read changed 0 = 24 := by
  rw [read, changed, pointedPolynomialSubstitution_coord]
  change atUnit (aeval (fun i ↦ input ≫ coord R 2 2 i) (X 1 + mixed)) = 24
  simp only [mixed, map_add, map_mul, MvPolynomial.aeval_X]
  change read input 1 + read input 0 * read input 1 = 24
  rw [input_read, input_read]
  decide

private theorem changed_read_one : read changed 1 = 3 := by
  rw [read, changed, pointedPolynomialSubstitution_coord]
  change atUnit (aeval (fun i ↦ input ≫ coord R 2 2 i) (X 0)) = 3
  rw [MvPolynomial.aeval_X]
  exact input_read 0

private def observation : Pol := X 0 + mixed + cubic

private theorem read_pullback_observation :
    atUnit (truncatedEvaluation R 2 input (pullback (residue observation))) = 15 := by
  rw [pullback_mk, truncatedEvaluation_mk]
  simp only [observation, mixed, cubic, map_add, map_mul, map_pow, MvPolynomial.bind₁_X_right]
  rw [show family 0 = X 1 + mixed from rfl, show family 1 = X 0 from rfl]
  simp only [mixed, map_add, map_mul, MvPolynomial.aeval_X]
  change (read input 1 + read input 0 * read input 1) +
    (read input 1 + read input 0 * read input 1) * read input 0 +
    (read input 1 + read input 0 * read input 1) * read input 0 ^ 2 = 15
  rw [input_read, input_read]
  decide

private theorem read_changed_observation :
    atUnit (truncatedEvaluation R 2 changed (residue observation)) = 15 := by
  rw [truncatedEvaluation_mk]
  simp only [observation, mixed, cubic, map_add, map_mul, map_pow, MvPolynomial.aeval_X]
  change read changed 0 + read changed 0 * read changed 1 +
    read changed 0 * read changed 1 ^ 2 = 15
  rw [changed_read_zero, changed_read_one]
  decide

example : atUnit (truncatedEvaluation R 2 input (pullback (residue observation))) =
    atUnit (truncatedEvaluation R 2 changed (residue observation)) :=
  read_pullback_observation.trans read_changed_observation.symm

example : atUnit (truncatedEvaluation R 2 changed (residue mixed)) = 18 := by
  rw [truncatedEvaluation_mk]
  simp only [mixed, map_mul, MvPolynomial.aeval_X]
  change read changed 0 * read changed 1 = 18
  rw [changed_read_zero, changed_read_one]
  decide

private theorem cubic_residue : residue cubic = 0 := by
  change Ideal.Quotient.mk (J ^ 3) cubic = 0
  apply Ideal.Quotient.eq_zero_iff_mem.2
  have hx : (X 0 : Pol) ∈ J := Ideal.subset_span ⟨0, rfl⟩
  have hy : (X 1 : Pol) ∈ J := Ideal.subset_span ⟨1, rfl⟩
  have h := Ideal.mul_mem_mul hx (Ideal.pow_mem_pow hy 2)
  rwa [← pow_succ'] at h

example : pullback (residue cubic) = 0 := by rw [cubic_residue, map_zero]

example : (truncatedEvaluation R 2 input).comp pullback = truncatedEvaluation R 2 changed :=
  truncatedEvaluation_comp_truncatedBind R 2 family pointed input

end HigherTupleTruncatedSubstitutionTest
