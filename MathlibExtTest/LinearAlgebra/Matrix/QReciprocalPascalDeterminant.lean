/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.QReciprocalPascalDeterminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Small determinants of the reciprocal Gaussian Pascal matrix

The symbolic checks expand the Gaussian recursion and the determinant independently of the
product formula. The order-three fraction is regular at `1` after cancellation.
-/

namespace Matrix.QReciprocalPascal.Examples

open Polynomial

local notation "q" => (RatFunc.X : RatFunc ℚ)

private theorem map_ne_zero_of_eval_one (P : ℚ[X]) (h : P.eval 1 ≠ 0) :
    algebraMap ℚ[X] (RatFunc ℚ) P ≠ 0 :=
  RatFunc.algebraMap_ne_zero fun hP ↦ h (by simp [hP])

private theorem one_add_q_ne_zero : 1 + q ≠ 0 := by
  have h := map_ne_zero_of_eval_one (1 + X) (by norm_num)
  rw [_root_.map_add, _root_.map_one, RatFunc.algebraMap_X] at h
  exact h

/-- The order-one matrix has the single entry `1`. -/
example : (qReciprocalPascal 1).det = 1 := by
  rw [Matrix.det_fin_one]
  simp [qReciprocalPascal]

/-- Direct order-two determinant, with diagonal denominators `1` and `1 + q`. -/
private theorem det_two : (qReciprocalPascal 2).det = -q / (1 + q) := by
  rw [Matrix.det_fin_two]
  norm_num [qReciprocalPascal, MathlibExt.gaussBinom]
  field_simp [one_add_q_ne_zero]
  ring

/-- Check both conclusions of the public theorem against the independent order-two value. -/
example :
    let p := MathlibExt.qPochFin q
    q ^ (∑ h : Fin 2, h.val ^ 2) *
        (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, (q ^ j.val - q ^ i.val)) *
        (∏ i : Fin 2, (p i.val) ^ 2 / p (i.val + 1)) = -q / (1 + q) ∧
      (qReciprocalPascal 2).det ≠ 0 :=
  ⟨(det_product 2).1.symm.trans det_two, (det_product 2).2⟩

private theorem matrix_three : qReciprocalPascal 3 =
    !![1, 1, 1;
       1, (1 + q)⁻¹, (1 + q + q ^ 2)⁻¹;
       1, (1 + q + q ^ 2)⁻¹, ((1 + q + q ^ 2) * (1 + q ^ 2))⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [qReciprocalPascal, MathlibExt.gaussBinom]
  all_goals (try simp only [← _root_.mul_inv_rev, _root_.inv_inj]); ring

/-- Direct expansion at order three. -/
private theorem det_three : (qReciprocalPascal 3).det =
    -q ^ 6 / ((1 + q) * (1 + q + q ^ 2) ^ 2 * (1 + q ^ 2)) := by
  have h₂ : 1 + q + q ^ 2 ≠ 0 := by
    have h := map_ne_zero_of_eval_one (1 + X + X ^ 2) (by norm_num)
    rw [_root_.map_add, _root_.map_add, _root_.map_one, _root_.map_pow, RatFunc.algebraMap_X] at h
    exact h
  have h₃ : 1 + q ^ 2 ≠ 0 := by
    have h := map_ne_zero_of_eval_one (1 + X ^ 2) (by norm_num)
    rw [_root_.map_add, _root_.map_one, _root_.map_pow, RatFunc.algebraMap_X] at h
    exact h
  rw [matrix_three, Matrix.det_fin_three]
  simp
  field_simp [one_add_q_ne_zero, h₂, h₃]
  ring

private noncomputable def denThree : ℚ[X] := (1 + X) * (1 + X + X ^ 2) ^ 2 * (1 + X ^ 2)

/-- If the displayed denominator is regular at `t`, so is the canonical one, which divides it. -/
private theorem eval_fraction (r : RatFunc ℚ) (P D : ℚ[X]) (t : ℚ) (ht : D.eval t ≠ 0)
    (hr : r = algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) D) :
    RatFunc.eval (RingHom.id ℚ) t r = P.eval t / D.eval t := by
  have hd : D ≠ 0 := fun h ↦ ht (by simp [h])
  have hreg : r.denom.eval t ≠ 0 := by
    obtain ⟨s, hs⟩ := (RatFunc.denom_dvd (x := r) hd).mpr ⟨P, hr⟩
    intro hz
    exact ht (by rw [hs, Polynomial.eval_mul, hz, zero_mul])
  simp only [RatFunc.eval, Polynomial.eval₂_id]
  apply (div_eq_div_iff hreg ht).mpr
  have h := (RatFunc.num_mul_eq_mul_denom_iff (p := P) (x := r) hd).mpr hr
  simpa only [Polynomial.eval_mul] using congrArg (Polynomial.eval t) h

private theorem eval_det_three (t : ℚ) (ht : denThree.eval t ≠ 0) :
    RatFunc.eval (RingHom.id ℚ) t (qReciprocalPascal 3).det = -t ^ 6 / denThree.eval t := by
  have h := eval_fraction (qReciprocalPascal 3).det (-X ^ 6) denThree t ht (by
    simpa only [denThree, map_neg, map_pow, map_mul, map_add, map_one, RatFunc.algebraMap_X]
      using det_three)
  simpa only [Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_X] using h

/-- At `q = 1` the cancelled numerator is `-1` and the denominator is `36`, not zero. -/
example : RatFunc.eval (RingHom.id ℚ) 1 (qReciprocalPascal 3).det = -1 / 36 := by
  rw [eval_det_three 1 (by norm_num [denThree])]
  norm_num [denThree]

/-- At `q = 2` a wrong exponent or sign gives a different rational number. -/
example :
    RatFunc.eval (RingHom.id ℚ) 2 (qReciprocalPascal 3).det ≠ -(2 ^ 5) / 735 ∧
    RatFunc.eval (RingHom.id ℚ) 2 (qReciprocalPascal 3).det ≠ 2 ^ 6 / 735 := by
  rw [eval_det_three 2 (by norm_num [denThree])]
  norm_num [denThree]

/-- Specialize the Gaussian recursion at `2`, then expand the order-four determinant along
its first row. This exact rational check is not a symbolic order-four identity. -/
example :
    Matrix.det (Matrix.of fun i j : Fin 4 ↦
      (MathlibExt.gaussBinom (2 : ℚ) (i.val + j.val) j.val)⁻¹) = 262144 / 158925375 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  decide +kernel

end Matrix.QReciprocalPascal.Examples
