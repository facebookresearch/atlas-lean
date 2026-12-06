/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleQuadraticChange
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
Over `ZMod 27`, the shear `A(x₀,x₁) = (x₀ + 2x₁,x₁)` and the mixed quadratic
`Q(x₀,x₁) = (0,x₀x₁)` give the two coordinate changes on actual order-two pairs.
The inverse correction affects both coordinates because it is multiplied by `A⁻¹`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj Matrix

namespace HigherTupleQuadraticChangeTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 27
private abbrev T := 𝟙_ Type
private abbrev D := higherInfinitesimalsTuple R 2 2
private abbrev M := Matrix (Fin 2) (Fin 2) (T ⟶ R)
private abbrev P := MvPolynomial (Fin 2) (T ⟶ R)

private def evaluation : (T ⟶ R) →+* R where
  toFun f := f PUnit.unit
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def read (x : T ⟶ D) (i : Fin 2) : R := evaluation (x ≫ coord R 2 2 i)

private def entry (values : Fin 2 → R) (i : Fin 2) : T ⟶ R := ↾fun _ ↦ values i

private theorem words (values : Fin 2 → R)
    (h : ∀ a b c : Fin 2, values a * values b * values c = 0) (word : Fin 3 → Fin 2) :
    (∏ j, entry values (word j)) = 0 := by
  apply ConcreteCategory.hom_ext
  intro stage
  rw [Fin.prod_univ_three]
  exact h (word 0) (word 1) (word 2)

private def sample (values : Fin 2 → R)
    (h : ∀ a b c : Fin 2, values a * values b * values c = 0) : T ⟶ D :=
  higherInfinitesimalsTuple.lift R 2 2 (entry values) (words values h)

private theorem read_sample (values : Fin 2 → R) (h) : read (sample values h) = values := by
  funext i
  exact congrArg evaluation (higherInfinitesimalsTuple.lift_coord R 2 2 _ _ i)

private def source : T ⟶ D := sample ![3, 6] (by decide)
private def target : T ⟶ D := sample ![6, 6] (by decide)

private def shear : Mˣ where
  val := Matrix.transvection 0 1 2
  inv := Matrix.transvection 0 1 (-2)
  val_inv := by rw [Matrix.transvection_mul_transvection_same 0 1 (by decide), add_neg_cancel,
    Matrix.transvection_zero]
  inv_val := by rw [Matrix.transvection_mul_transvection_same 0 1 (by decide), neg_add_cancel,
    Matrix.transvection_zero]

private def quadratics (i : Fin 2) : P :=
  if i = 0 then 0 else MvPolynomial.X 0 * MvPolynomial.X 1

private theorem quadratics_homogeneous (i : Fin 2) : (quadratics i).IsHomogeneous 2 := by
  unfold quadratics
  split
  · exact MvPolynomial.isHomogeneous_zero (Fin 2) (T ⟶ R) 2
  · exact (MvPolynomial.isHomogeneous_X (T ⟶ R) (0 : Fin 2)).mul
      (MvPolynomial.isHomogeneous_X (T ⟶ R) (1 : Fin 2))

private abbrev changeEquiv := quadraticChange R shear quadratics quadratics_homogeneous

private theorem read_shear (c : T ⟶ R) (z : Fin 2 → (T ⟶ R)) :
    (fun i ↦ evaluation ((Matrix.transvection (0 : Fin 2) 1 c *ᵥ z) i)) =
      ![evaluation (z 0) + evaluation c * evaluation (z 1), evaluation (z 1)] := by
  funext j
  fin_cases j <;> simp [Matrix.transvection, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.one_apply, Matrix.single_apply]

private theorem read_quadratic (z : Fin 2 → (T ⟶ R)) :
    (fun i ↦ evaluation (MvPolynomial.aeval z (quadratics i))) =
      ![0, evaluation (z 0) * evaluation (z 1)] := by
  funext j
  fin_cases j <;> simp [quadratics]

private theorem read_forward (x : T ⟶ D) :
    read (changeEquiv x) = ![read x 0 + 2 * read x 1, read x 1 + read x 0 * read x 1] := by
  have h (i : Fin 2) := congrArg evaluation
    (quadraticChange_apply_coord R shear quadratics quadratics_homogeneous x i)
  have hs (i : Fin 2) := congrFun (read_shear 2 (fun i ↦ x ≫ coord R 2 2 i)) i
  have hq (i : Fin 2) := congrFun (read_quadratic (fun i ↦ x ≫ coord R 2 2 i)) i
  funext i
  simp only [map_add] at h
  change evaluation (changeEquiv x ≫ coord R 2 2 i) = _
  rw [h i]
  change evaluation ((Matrix.transvection 0 1 2 *ᵥ (fun j ↦ x ≫ coord R 2 2 j)) i) + _ = _
  rw [hs i, hq i]
  fin_cases i <;> simp [read, map_ofNat]

private theorem read_backward (y : T ⟶ D) :
    read (changeEquiv.symm y) =
      ![read y 0 - 2 * read y 1 + 2 * ((read y 0 - 2 * read y 1) * read y 1),
        read y 1 - (read y 0 - 2 * read y 1) * read y 1] := by
  let z := shear.inv *ᵥ (fun i ↦ y ≫ coord R 2 2 i)
  let q := fun i ↦ MvPolynomial.aeval z (quadratics i)
  have hs (i : Fin 2) := congrFun (read_shear (-2) (fun i ↦ y ≫ coord R 2 2 i)) i
  have hq (i : Fin 2) := congrFun (read_quadratic z) i
  have hsq (i : Fin 2) := congrFun (read_shear (-2) q) i
  funext i
  have h := congrArg evaluation
    (quadraticChange_symm_apply_coord R shear quadratics quadratics_homogeneous y i)
  change evaluation ((changeEquiv.symm y) ≫ coord R 2 2 i) =
    evaluation (z i - ((Matrix.transvection 0 1 (-2)) *ᵥ q) i) at h
  have hz (i : Fin 2) : evaluation (z i) = ![read y 0 + -(2 : R) * read y 1, read y 1] i := by
    exact hs i
  change evaluation ((changeEquiv.symm y) ≫ coord R 2 2 i) = _
  rw [h, map_sub, hz, hsq]
  change _ - ![evaluation (q 0) + evaluation (-2) * evaluation (q 1), evaluation (q 1)] i = _
  rw [hq 0, hq 1, hz 0, hz 1, map_neg, map_ofNat]
  fin_cases i <;> simp [sub_eq_add_neg, neg_mul, add_assoc]

example : read (changeEquiv source) = ![15, 24] := by
  rw [read_forward]
  simp only [source, read_sample]
  decide

example : read (changeEquiv.symm target) = ![3, 15] := by
  rw [read_backward]
  simp only [target, read_sample]
  decide

-- The linear inverse alone gives `(21,6)` at the independent target.
private theorem linear_inverse_read :
    (fun i ↦ evaluation ((shear.inv *ᵥ (fun j ↦ target ≫ coord R 2 2 j)) i)) = ![21, 6] := by
  change (fun i ↦ evaluation ((Matrix.transvection 0 1 (-2) *ᵥ
    (fun j ↦ target ≫ coord R 2 2 j)) i)) = _
  rw [read_shear, map_neg, map_ofNat]
  change ![read target 0 + -(2 : R) * read target 1, read target 1] = _
  simp only [target, read_sample]
  decide

example : read (changeEquiv.symm target) ≠
    (fun i ↦ evaluation ((shear.inv *ᵥ (fun j ↦ target ≫ coord R 2 2 j)) i)) := by
  rw [linear_inverse_read, read_backward]
  simp only [target, read_sample]
  decide

example : read (changeEquiv.symm (changeEquiv source)) = ![3, 6] := by
  rw [read_backward, read_forward]
  simp only [source, read_sample]
  decide

example : read (changeEquiv (changeEquiv.symm target)) = ![6, 6] := by
  rw [read_forward, read_backward]
  simp only [target, read_sample]
  decide

end HigherTupleQuadraticChangeTest
