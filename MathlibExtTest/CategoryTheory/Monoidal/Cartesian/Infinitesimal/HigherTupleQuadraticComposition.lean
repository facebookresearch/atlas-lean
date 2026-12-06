/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleQuadraticComposition
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
The two shears do not commute. On `(3,6)` over `ZMod 27`, the ordered linear part gives
`(15,21)`, and the two quadratic terms add `(9,9)` and `(9,0)`. The composite gives `(6,3)`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple MvPolynomial
open scoped CommRingObj RingObj Matrix

namespace HigherTupleQuadraticCompositionTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 27
private abbrev T := 𝟙_ Type
private abbrev D := higherInfinitesimalsTuple R 2 2
private abbrev M := Matrix (Fin 2) (Fin 2) (T ⟶ R)
private abbrev P := MvPolynomial (Fin 2) (T ⟶ R)

private def evaluation : (T ⟶ R) →+* R where
  toFun arrow := arrow PUnit.unit
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private abbrev coords (x : T ⟶ D) (i : Fin 2) := x ≫ coord R 2 2 i
private abbrev values (z : Fin 2 → (T ⟶ R)) := fun i ↦ evaluation (z i)
private abbrev read (x : T ⟶ D) := values (coords x)

private def inputValues : Fin 2 → R := ![3, 6]

private def input : T ⟶ D :=
  higherInfinitesimalsTuple.lift R 2 2 (fun i ↦ ↾fun _ ↦ inputValues i) (by
    intro word
    apply ConcreteCategory.hom_ext
    intro stage
    rw [Fin.prod_univ_three]
    exact (by decide : ∀ a b c, inputValues a * inputValues b * inputValues c = 0)
      (word 0) (word 1) (word 2))

private theorem read_input : read input = inputValues := by
  funext i
  exact congrArg evaluation (higherInfinitesimalsTuple.lift_coord R 2 2 _ _ i)

private def shear (i j : Fin 2) (hne : i ≠ j) (c : T ⟶ R) : Mˣ where
  val := Matrix.transvection i j c
  inv := Matrix.transvection i j (-c)
  val_inv := by rw [Matrix.transvection_mul_transvection_same i j hne, add_neg_cancel,
    Matrix.transvection_zero]
  inv_val := by rw [Matrix.transvection_mul_transvection_same i j hne, neg_add_cancel,
    Matrix.transvection_zero]

private abbrev A := shear 0 1 (by decide) 2
private abbrev B := shear 1 0 (by decide) 1

private def Q (j : Fin 2) : P := if j = 0 then X 0 * X 0 else 0
private def S (j : Fin 2) : P := if j = 0 then X 0 * X 1 else 0

private theorem hQ (j : Fin 2) : (Q j).IsHomogeneous 2 := by
  unfold Q
  split
  · exact (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
  · exact isHomogeneous_zero _ _ _

private theorem hS (j : Fin 2) : (S j).IsHomogeneous 2 := by
  unfold S
  split
  · exact (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
  · exact isHomogeneous_zero _ _ _

private abbrev first := quadraticChange R A Q hQ
private abbrev second := quadraticChange R B S hS
private abbrev correction := quadraticCompositeCorrection A.val B.val Q S
private abbrev combined := quadraticChange R (B * A) correction
  (quadraticCompositeCorrection_homogeneous A.val B.val Q S hQ hS)

private theorem readA (z : Fin 2 → (T ⟶ R)) :
    values (A.val *ᵥ z) = ![values z 0 + 2 * values z 1, values z 1] := by
  funext j
  change evaluation ((Matrix.transvection 0 1 2 *ᵥ z) j) = _
  fin_cases j <;> simp [Matrix.transvection, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.one_apply, Matrix.single_apply, map_ofNat, values]

private theorem readB (z : Fin 2 → (T ⟶ R)) :
    values (B.val *ᵥ z) = ![values z 0, values z 0 + values z 1] := by
  funext j
  change evaluation ((Matrix.transvection 1 0 1 *ᵥ z) j) = _
  fin_cases j <;> simp [Matrix.transvection, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.one_apply, Matrix.single_apply, values]

private theorem readQ (z : Fin 2 → (T ⟶ R)) :
    values (fun j ↦ aeval z (Q j)) = ![values z 0 * values z 0, 0] := by
  funext j
  change evaluation (aeval z (Q j)) = _
  fin_cases j <;> simp [Q, values]

private theorem readS (z : Fin 2 → (T ⟶ R)) :
    values (fun j ↦ aeval z (S j)) = ![values z 0 * values z 1, 0] := by
  funext j
  change evaluation (aeval z (S j)) = _
  fin_cases j <;> simp [S, values]

private theorem read_first (x : T ⟶ D) :
    read (first x) = ![read x 0 + 2 * read x 1 + read x 0 * read x 0, read x 1] := by
  funext j
  have h := congrArg evaluation (quadraticChange_apply_coord R A Q hQ x j)
  simp only [map_add] at h
  change read (first x) j = values (A.val *ᵥ coords x) j +
    values (fun i ↦ aeval (coords x) (Q i)) j at h
  rw [h, readA, readQ]
  fin_cases j <;> simp

private theorem read_second (x : T ⟶ D) :
    read (second x) = ![read x 0 + read x 0 * read x 1, read x 0 + read x 1] := by
  funext j
  have h := congrArg evaluation (quadraticChange_apply_coord R B S hS x j)
  simp only [map_add] at h
  change read (second x) j = values (B.val *ᵥ coords x) j +
    values (fun i ↦ aeval (coords x) (S i)) j at h
  rw [h, readB, readS]
  fin_cases j <;> simp

private theorem read_input_values : values (coords input) = inputValues := read_input

private theorem read_BA : values ((B * A).val *ᵥ coords input) = ![15, 21] := by
  change values ((B.val * A.val) *ᵥ coords input) = _
  rw [← Matrix.mulVec_mulVec, readB, readA, read_input_values]
  decide

private theorem read_AB : values ((A * B).val *ᵥ coords input) = ![21, 9] := by
  change values ((A.val * B.val) *ᵥ coords input) = _
  rw [← Matrix.mulVec_mulVec, readA, readB, read_input_values]
  decide

private theorem read_BQ : values (B.val *ᵥ (fun j ↦ aeval (coords input) (Q j))) = ![9, 9] := by
  rw [readB, readQ, read_input_values]
  decide

private theorem read_SA : values (fun j ↦ aeval (A.val *ᵥ coords input) (S j)) = ![9, 0] := by
  rw [readS, readA, read_input_values]
  decide

-- Compute the two paths by their actual coordinate laws, not by their agreement.
example : read (second (first input)) = ![6, 3] := by
  rw [read_second, read_first, read_input]
  decide

example : read (first (second input)) = ![21, 9] := by
  rw [read_first, read_second, read_input]
  decide

example : read (combined input) = ![6, 3] := by
  funext j
  have h := congrArg evaluation (quadraticChange_apply_coord R (B * A) correction
    (quadraticCompositeCorrection_homogeneous A.val B.val Q S hQ hS) input j)
  rw [aeval_quadraticCompositeCorrection] at h
  simp only [map_add] at h
  change read (combined input) j = values ((B * A).val *ᵥ coords input) j +
    (values (B.val *ᵥ (fun i ↦ aeval (coords input) (Q i))) j +
      values (fun i ↦ aeval (A.val *ᵥ coords input) (S i)) j) at h
  rw [h, read_BA, read_BQ, read_SA]
  fin_cases j <;> decide

example : values ((A * B).val *ᵥ coords input) ≠ values ((B * A).val *ᵥ coords input) := by
  rw [read_AB, read_BA]
  decide

example : first.trans second = combined := quadraticChange_trans R A B Q S hQ hS

end HigherTupleQuadraticCompositionTest
