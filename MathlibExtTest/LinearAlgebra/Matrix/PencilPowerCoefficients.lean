/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PencilPowerCoefficients
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for partial recursion for powers of a matrix pencil

For the integer matrices `P = [[2, 3], [5, 7]]`, `Q = [[11, 13], [17, 19]]` and the vector
`v = (23, 29)`, the coefficient vectors `F_k(i) = [yᵏ] (P + y Q)ⁱ v` at `(k, i) = (0, 0)`,
`(0, 1)`, `(1, 1)`, `(1, 0)`, `(0, 2)` and `(1, 2)`, and the differences `D^1_0(1)`, `D^2_0(1)` and
`D^1_1(1)`, all computed from the definitions; `backDiff` of `n ↦ n² + 3 n + 5` at `0` and `2`; the
partial-recursion approximation for `1 × 1` matrices `(3)`, `(5)` with `u = (11)`, `v = (7)`,
`λ = 2`, `n = 4`, `k = 1` and `α = 1` or `α = 2`, and for `P`, `Q` over `ℝ` with `u = (23, 29)`,
`v = (31, 37)`, `λ = 2`, `n = 3`, `k = 1`, `α = 0`; and an instance of
`exists_isBigO_pencilDiff_sub` for `P = (1/2) I`, whose powers converge to `0` at rate `1/2`.
-/

@[expose] public section

open Polynomial Matrix Finset
open MathlibExt.LinearAlgebra.Matrix.PencilPowerCoefficients

namespace MathlibExtTest.LinearAlgebra.Matrix.PencilPowerCoefficients

/-- The matrix `P = [[2, 3], [5, 7]]`. -/
def P : Matrix (Fin 2) (Fin 2) ℤ := !![2, 3; 5, 7]

/-- The matrix `Q = [[11, 13], [17, 19]]`. -/
def Q : Matrix (Fin 2) (Fin 2) ℤ := !![11, 13; 17, 19]

/-- The vector `v = (23, 29)`. -/
def v : Fin 2 → ℤ := ![23, 29]

/-- `F_0(0) = v`. -/
example : pencilCoeff P Q v 0 0 = ![23, 29] := by
  funext r
  fin_cases r <;> simp [pencilCoeff, v]

/-- `F_0(1) = P v = (133, 318)`. -/
example : pencilCoeff P Q v 0 1 = ![133, 318] := by
  funext r
  fin_cases r <;> simp [pencilCoeff, mulVec, dotProduct, Fin.sum_univ_two, P, Q, v]

/-- `F_1(1) = Q v = (630, 942)`. -/
example : pencilCoeff P Q v 1 1 = ![630, 942] := by
  funext r
  fin_cases r <;> simp [pencilCoeff, mulVec, dotProduct, Fin.sum_univ_two, P, Q, v]

/-- `F_1(0) = 0`. -/
example : pencilCoeff P Q v 1 0 = 0 := by
  funext r
  fin_cases r <;> simp [pencilCoeff, v]

/-- `F_0(2) = P² v = (1220, 2891)`. -/
example : pencilCoeff P Q v 0 2 = ![1220, 2891] := by
  funext r
  fin_cases r <;> simp [pencilCoeff, sq, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
    P, Q, v]

/-- `F_1(2) = P Q v + Q P v = (9683, 18047)`. -/
example : pencilCoeff P Q v 1 2 = ![9683, 18047] := by
  funext r
  fin_cases r <;> simp [pencilCoeff, sq, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
    P, Q, v, add_mul, mul_add, mul_assoc, coeff_X_mul]

/-- The sequence `f(n) = n² + 3 n + 5`, with values `5, 9, 15, 23, …`. -/
def f : ℕ → ℤ := fun n => n ^ 2 + 3 * n + 5

/-- `backDiff f 0 = f 0 = 5`. -/
example : backDiff f 0 = 5 := by decide

/-- `backDiff f 2 = f 2 - f 1 = 6`. -/
example : backDiff f 2 = 6 := by decide

/-- `D^1_0(1) = F_0(1) - F_0(0) = P v - v = (110, 289)`. -/
example : pencilDiff P Q v 0 1 1 = ![110, 289] := by
  funext r
  fin_cases r <;> simp [pencilDiff, backDiff, pencilCoeff, mulVec, dotProduct, Fin.sum_univ_two,
    P, Q, v]

/-- `D^2_0(1) = D^1_0(1) - D^1_0(0) = P v - 2 v = (87, 260)`. -/
example : pencilDiff P Q v 0 2 1 = ![87, 260] := by
  funext r
  fin_cases r <;> simp [pencilDiff, backDiff, pencilCoeff, mulVec, dotProduct, Fin.sum_univ_two,
    P, Q, v]

/-- `D^1_1(1) = F_1(1) - F_1(0) = Q v = (630, 942)`. -/
example : pencilDiff P Q v 1 1 1 = ![630, 942] := by
  funext r
  fin_cases r <;> simp [pencilDiff, backDiff, pencilCoeff, mulVec, dotProduct, Fin.sum_univ_two,
    P, Q, v]

/-- The `1 × 1` matrix `(3)`. -/
noncomputable def P₁ : Matrix (Fin 1) (Fin 1) ℝ := !![3]

/-- The `1 × 1` matrix `(5)`. -/
noncomputable def Q₁ : Matrix (Fin 1) (Fin 1) ℝ := !![5]

/-- The partial-recursion approximation with `u = (11)`, `v = (7)`, `λ = 2`, `n = 4`, `k = 1`,
`α = 1`: with `P̃ = 3/2` and `Q̃ = 5/2`, `D^0_1(1) = F_1(1) = 35/2` and
`D^1_1(2) = F_1(2) - F_1(1) = 105/2 - 35/2 = 35`, so the value is
`2⁴ (C(3, 0) · 11 · 35/2 + C(3, 1) · 11 · 35) = 21560`. -/
example : partialRecursionApprox ![11] P₁ Q₁ ![7] 2 4 1 1 = 21560 := by
  simp [partialRecursionApprox, pencilDiff, backDiff, pencilCoeff, Finset.sum_range_succ,
    dotProduct, mulVec, sq, Matrix.mul_apply, P₁, Q₁, add_mul, mul_add, mul_assoc, coeff_X_mul]
  norm_num

/-- The same approximation at `α = 2`: `D^0_1(2) = F_1(2) = 105/2` and
`D^1_1(3) = F_1(3) - F_1(2) = 945/8 - 105/2 = 525/8`, so the value is
`2⁴ (C(2, 0) · 11 · 105/2 + C(2, 1) · 11 · 525/8) = 32340`. -/
example : partialRecursionApprox ![11] P₁ Q₁ ![7] 2 4 1 2 = 32340 := by
  simp [partialRecursionApprox, pencilDiff, backDiff, pencilCoeff, Finset.sum_range_succ,
    dotProduct, mulVec, pow_succ, Matrix.mul_apply, P₁, Q₁, add_mul, mul_add, mul_assoc,
    coeff_X_mul]
  norm_num

/-- The `2 × 2` matrix `[[2, 3], [5, 7]]` over `ℝ`. -/
noncomputable def P₂ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 3; 5, 7]

/-- The `2 × 2` matrix `[[11, 13], [17, 19]]` over `ℝ`. -/
noncomputable def Q₂ : Matrix (Fin 2) (Fin 2) ℝ := !![11, 13; 17, 19]

/-- The partial-recursion approximation with `u = (23, 29)`, `v = (31, 37)`, `λ = 2`, `n = 3`,
`k = 1`, `α = 0`: `D^0_1(0) = F_1(0) = 0` and `D^1_1(1) = F_1(1) - F_1(0) = Q̃ v`, so the value is
`2³ · C(3, 1) · (u ⬝ Q v) / 2 = 12 · 54576 = 654912`. -/
example : partialRecursionApprox ![23, 29] P₂ Q₂ ![31, 37] 2 3 1 0 = 654912 := by
  simp [partialRecursionApprox, pencilDiff, backDiff, pencilCoeff, Finset.sum_range_succ,
    dotProduct, mulVec, Fin.sum_univ_two, P₂, Q₂, mul_assoc, coeff_C, coeff_one]
  norm_num

/-- The powers of `P = (1/2) I` converge to `0` at rate `1/2`, so `D^1_1(i) - C_1 = O((1/2)^{i/2})`
for some vector `C_1`. -/
example (Q : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    ∃ C : Fin 2 → ℝ, (fun i => pencilDiff ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) Q v 1 1 i -
      C) =O[Filter.atTop] fun i : ℕ => (1 / 2 : ℝ) ^ ((i : ℝ) / (1 + 1)) := by
  have h := exists_isBigO_pencilDiff_sub ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) Q 0 v
    (K := 1) (ν := 1 / 2) (by norm_num) (by norm_num) (fun n w => by
      rw [smul_pow, one_pow, smul_mulVec, one_mulVec, zero_mulVec, sub_zero, norm_smul,
        norm_pow, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), one_mul]) 1
  simpa using h

end MathlibExtTest.LinearAlgebra.Matrix.PencilPowerCoefficients
