/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PMatrixSignCriterion
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Two examples for the coordinate sign property of P-matrices

A P-matrix need not have a positive quadratic form. Conversely, checking just the
order-one and full-size principal minors can miss a vector with no positive coordinate
product. Both examples below are checked directly, without the characterization theorem.
-/

namespace PSign.Examples

open Matrix

/- A unit upper triangular shear. -/
private def shear : Matrix (Fin 2) (Fin 2) ℝ := !![1, 4; 0, 1]

private lemma shear_not_isSymm : ¬ shear.IsSymm := by
  intro h
  have he := h.apply 0 1
  norm_num [shear] at he

/- Keeping the rows in `s` and replacing the others by identity rows leaves the matrix
upper triangular with both diagonal entries equal to one. This includes `s = ∅`. -/
private lemma shear_principalMinor (s : Finset (Fin 2)) :
    (shear.submatrix (Subtype.val : s → Fin 2) Subtype.val).det = 1 := by
  rw [← Matrix.det_piecewise_one_eq_submatrix_det, Matrix.det_fin_two]
  by_cases h₀ : 0 ∈ s <;> by_cases h₁ : 1 ∈ s <;>
    simp [Finset.piecewise, shear, h₀, h₁]

/- For any nonzero vector the last nonzero coordinate is unchanged by the shear,
so its coordinate product is a strictly positive square. -/
private lemma shear_exists_positive {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    ∃ i, 0 < x i * (shear *ᵥ x) i := by
  by_cases h₁ : x 1 = 0
  · have h₀ : x 0 ≠ 0 := by
      intro hz
      apply hx
      funext i
      fin_cases i <;> assumption
    refine ⟨0, ?_⟩
    simpa [shear, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h₁] using mul_self_pos.mpr h₀
  · refine ⟨1, ?_⟩
    simpa [shear, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using mul_self_pos.mpr h₁

/- The vector where the first coordinate product outweighs the positive second one. -/
private def shearWitness : Fin 2 → ℝ := ![1, -1]

private lemma shear_witness_form : shearWitness ⬝ᵥ (shear *ᵥ shearWitness) = -2 := by
  norm_num [shearWitness, shear, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma shear_witness_second : shearWitness 1 * (shear *ᵥ shearWitness) 1 = 1 := by
  norm_num [shearWitness, shear, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/- A strictly positive coordinate product can coexist with a negative total. -/
private lemma shear_witness_signs :
    shearWitness ⬝ᵥ (shear *ᵥ shearWitness) < 0 ∧
      0 < shearWitness 1 * (shear *ᵥ shearWitness) 1 := by
  rw [shear_witness_form, shear_witness_second]
  norm_num

/- Positive diagonal and positive determinant do not suffice in dimension three. -/
private def mixed : Matrix (Fin 3) (Fin 3) ℝ := !![1, 2, 0; 2, 1, 2; 0, -2, 1]

private lemma mixed_diag (i : Fin 3) : mixed i i = 1 := by
  fin_cases i <;> rfl

private lemma mixed_det : mixed.det = 1 := by
  norm_num [mixed, Matrix.det_fin_three]

/- The first two rows and columns give the missing order-two test. -/
private lemma mixed_leading_principalMinor :
    (mixed.submatrix (Subtype.val : ({0, 1} : Finset (Fin 3)) → Fin 3) Subtype.val).det = -3 := by
  rw [← Matrix.det_piecewise_one_eq_submatrix_det, Matrix.det_fin_three]
  norm_num [Finset.piecewise, mixed, Matrix.one_apply]

/- Checking only the diagonal and the full determinant misses a negative minor. -/
private lemma mixed_minor_signs :
    (∀ i, 0 < mixed i i) ∧ 0 < mixed.det ∧
      ∃ s : Finset (Fin 3), s.card = 2 ∧
        (mixed.submatrix (Subtype.val : s → Fin 3) Subtype.val).det < 0 := by
  refine ⟨fun i ↦ (mixed_diag i).symm ▸ zero_lt_one, mixed_det.symm ▸ zero_lt_one,
    {0, 1}, by decide, ?_⟩
  rw [mixed_leading_principalMinor]
  norm_num

/- A nonzero vector supported on the indices of the negative minor. -/
private def mixedWitness : Fin 3 → ℝ := ![1, -1, 0]

private lemma mixed_witness_ne_zero : mixedWitness ≠ 0 := by
  intro h
  have he := congrFun h 0
  norm_num [mixedWitness] at he

private lemma mixed_witness_products :
    (fun i ↦ mixedWitness i * (mixed *ᵥ mixedWitness) i) = ![-1, -1, 0] := by
  funext i
  fin_cases i <;> norm_num [mixedWitness, mixed, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/- There is no strictly positive coordinate product, although the last one is zero. -/
private lemma mixed_witness_no_positive :
    ¬ ∃ i, 0 < mixedWitness i * (mixed *ᵥ mixedWitness) i := by
  rintro ⟨i, hi⟩
  rw [congrFun mixed_witness_products i] at hi
  fin_cases i <;> norm_num at hi

-- Apply the criterion in both directions and compare with the independently computed minors.
example : ∀ s : Finset (Fin 2),
    0 < (shear.submatrix (Subtype.val : s → Fin 2) Subtype.val).det :=
  (principalMinors_pos_iff_sign_nonreversal shear).mpr (fun _ hx ↦ shear_exists_positive hx)

example : ¬ ∀ s : Finset (Fin 3),
    0 < (mixed.submatrix (Subtype.val : s → Fin 3) Subtype.val).det := by
  intro h
  exact mixed_witness_no_positive
    ((principalMinors_pos_iff_sign_nonreversal mixed).mp h mixedWitness mixed_witness_ne_zero)

end PSign.Examples
