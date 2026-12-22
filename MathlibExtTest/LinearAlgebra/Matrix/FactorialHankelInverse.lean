/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.FactorialHankelInverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Exact checks of Habermann's inverse

The small matrices and their products are computed from the public definitions alone. The final
example uses the public two-sided inverse theorem at arbitrary positive size.
-/

open Matrix Finset

private abbrev castInverse (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  (factorialHankelInv n).map (Int.castRingHom ℚ)

example : factorialHankel 1 = !![1] ∧ factorialHankelInv 1 = !![1] := by decide +kernel

example : factorialHankel 2 = !![1, 1 / 2; 1 / 2, 1 / 6] ∧
    factorialHankelInv 2 = !![-2, 6; 6, -12] := by decide +kernel

/-- The `(1,1)` entry is neither the unshifted reciprocal nor the shifted ordinary factorial. -/
example : factorialHankel 2 1 1 ≠ (Nat.factorial (1 + 1) : ℚ)⁻¹ ∧
    factorialHankel 2 1 1 ≠ (Nat.factorial (1 + 1 + 1) : ℚ) := by decide +kernel

private lemma hankel_three : factorialHankel 3 =
    !![1, 1 / 2, 1 / 6; 1 / 2, 1 / 6, 1 / 24; 1 / 6, 1 / 24, 1 / 120] := by decide +kernel

private lemma inverse_three : factorialHankelInv 3 =
    !![3, -24, 60; -24, 168, -360; 60, -360, 720] := by decide

example : factorialHankel 4 =
    !![1, 1 / 2, 1 / 6, 1 / 24;
       1 / 2, 1 / 6, 1 / 24, 1 / 120;
       1 / 6, 1 / 24, 1 / 120, 1 / 720;
       1 / 24, 1 / 120, 1 / 720, 1 / 5040] := by decide +kernel

example : factorialHankelInv 4 =
    !![-4, 60, -360, 840; 60, -840, 4680, -10080;
       -360, 4680, -24480, 50400; 840, -10080, 50400, -100800] := by decide

/-- At `(2,3)` only the last summand survives. At `(3,2)` the last two survive. The
prefactors compensate for the different sums; using `n` for `n - 1` in the sign would negate
both entries. -/
example :
    (∑ k ∈ range (2 + 1), (((3 - 2 + k).choose 3 : ℕ) : ℤ) * (3 + k).choose k) = 10 ∧
    (∑ k ∈ range (3 + 1), (((3 - 3 + k).choose 2 : ℕ) : ℤ) * (3 + k).choose k) = 70 ∧
    factorialHankelInv 4 2 3 = 50400 ∧ factorialHankelInv 4 3 2 = 50400 := by decide

example : factorialHankel 1 * castInverse 1 = 1 ∧ castInverse 1 * factorialHankel 1 = 1 := by
  decide +kernel

example : factorialHankel 2 * castInverse 2 = 1 ∧ castInverse 2 * factorialHankel 2 = 1 := by
  decide +kernel

example : factorialHankel 3 * castInverse 3 = 1 ∧ castInverse 3 * factorialHankel 3 = 1 := by
  decide +kernel

example : factorialHankel 4 * castInverse 4 = 1 ∧ castInverse 4 * factorialHankel 4 = 1 := by
  decide +kernel

example : (factorialHankel 0).det = 1 := Matrix.det_isEmpty

/-- Direct six-term determinant expansion, independent of the inverse. -/
private lemma det_three : (factorialHankel 3).det = -1 / 8640 := by
  rw [Matrix.det_fin_three]
  decide +kernel

/-- Evaluate Mathlib's adjugate inverse rather than appealing to a product identity. -/
example : (factorialHankel 3)⁻¹ = castInverse 3 := by
  rw [Matrix.inv_def, det_three, Ring.inverse_eq_inv, hankel_three, Matrix.adjugate_fin_three]
  unfold castInverse
  rw [inverse_three]
  decide +kernel

example (n : ℕ) : (factorialHankel (n + 1))⁻¹ = castInverse (n + 1) :=
  Matrix.inv_eq_right_inv (FactorialHankel.integer_inverse (n + 1)).1
