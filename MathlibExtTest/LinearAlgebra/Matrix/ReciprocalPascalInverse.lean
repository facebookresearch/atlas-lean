/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ReciprocalPascalInverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Small reciprocal Pascal matrices

Test the public inverse theorem at size zero. For sizes one through three, compute the integer
witness from its adjugate and check both products directly, without using the theorem.
-/

open Matrix

namespace Matrix.ReciprocalPascal.Examples

private abbrev overQ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) := A.map (Int.castRingHom ℚ)

example : reciprocalPascal 0 * overQ (reciprocalPascalInv 0) = 1 ∧
    overQ (reciprocalPascalInv 0) * reciprocalPascal 0 = 1 := integer_inverse 0

-- The integer witness also agrees with the ordinary matrix inverse at every positive size.
example (n : ℕ) : (reciprocalPascal (n + 1))⁻¹ = overQ (reciprocalPascalInv (n + 1)) :=
  Matrix.inv_eq_right_inv (integer_inverse (n + 1)).1

private lemma r_one : reciprocalPascal 1 = !![(1 : ℚ)] := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [reciprocalPascal]

private lemma b_one : reciprocalPascalInv 1 = !![(1 : ℤ)] := by
  dsimp only [reciprocalPascalInv]
  erw [adjugate_fin_one, Matrix.one_mul]
  ext i j
  fin_cases i
  fin_cases j
  decide

private lemma products_one : reciprocalPascal 1 * overQ (reciprocalPascalInv 1) = 1 ∧
    overQ (reciprocalPascalInv 1) * reciprocalPascal 1 = 1 := by
  rw [r_one, b_one]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [overQ, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_succ]

example : (reciprocalPascal 1)⁻¹ = overQ (reciprocalPascalInv 1) :=
  Matrix.inv_eq_right_inv products_one.1

private lemma r_two : reciprocalPascal 2 = !![(1 : ℚ), 1; 1, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [reciprocalPascal, Nat.choose]

private lemma b_two : reciprocalPascalInv 2 = !![(-1 : ℤ), 2; 2, -2] := by
  dsimp only [reciprocalPascalInv]
  erw [adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma products_two : reciprocalPascal 2 * overQ (reciprocalPascalInv 2) = 1 ∧
    overQ (reciprocalPascalInv 2) * reciprocalPascal 2 = 1 := by
  rw [r_two, b_two]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [overQ, Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, Fin.sum_univ_succ]

example : (reciprocalPascal 2)⁻¹ = overQ (reciprocalPascalInv 2) :=
  Matrix.inv_eq_right_inv products_two.1

private lemma r_three :
    reciprocalPascal 3 = !![(1 : ℚ), 1, 1; 1, 1 / 2, 1 / 3; 1, 1 / 3, 1 / 6] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [reciprocalPascal, Nat.choose]

private lemma b_three :
    reciprocalPascalInv 3 = !![(1 : ℤ), -6, 6; -6, 30, -24; 6, -24, 18] := by
  unfold reciprocalPascalInv
  extract_lets L G H W
  have hh : H = !![(1 : ℤ), 0, 0; -2, 2, 0; 2, -8, 6] := by
    rw [show H = L.adjugate * G from rfl, adjugate_fin_three]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  -- Keep row zero, negate half of row one, and take half of row two.
  have hw : W = !![(1 : ℤ), 0, 0; 1, -1, 0; 1, -4, 3] := by
    ext i j
    dsimp only [W]
    rw [hh]
    fin_cases i <;> fin_cases j <;> decide
  rw [hh, hw]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma products_three : reciprocalPascal 3 * overQ (reciprocalPascalInv 3) = 1 ∧
    overQ (reciprocalPascalInv 3) * reciprocalPascal 3 = 1 := by
  rw [r_three, b_three]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [overQ, Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, Fin.sum_univ_succ]

example : (reciprocalPascal 3)⁻¹ = overQ (reciprocalPascalInv 3) :=
  Matrix.inv_eq_right_inv products_three.1

/-- Entry `(0, 1)` of the inverse is `-6`, not the ordinary Pascal entry `1`. -/
private lemma inv_three_ne_symmetric_pascal : (reciprocalPascal 3)⁻¹ ≠
    overQ (fun i j : Fin 3 ↦ ((i.val + j.val).choose i.val : ℤ)) := by
  intro heq
  rw [Matrix.inv_eq_right_inv products_three.1, b_three] at heq
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M 0 1) heq
  change ((-6 : ℤ) : ℚ) = ((1 : ℤ) : ℚ) at h
  norm_num at h

example : (reciprocalPascal 3).det = -1 / 36 := by
  rw [r_three, Matrix.det_fin_three]
  norm_num

end Matrix.ReciprocalPascal.Examples
