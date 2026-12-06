/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorContraction
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Tests for `MathlibExt.LinearAlgebra.TensorContraction`

* **Tensors.** `P(A, B, C)` of the constant tensor `1` on one index with `A = B = C = (2)` is
  `8`; `∑ₕ Xₕ ⊗ Xₕ ⊗ Xₕ` for `X = (1 2)` is `1 + 8 = 9`; the cubic form of the constant
  tensor `1` is `v³`, so it is `8` at `v = 2` and `-1` at `v = -1`.
* **Kronecker products.** Over two indices, `(2) ⊗ (2) = (4)`, and a zero factor gives `0`.
* **Singular values.** `1` is a lower bound for the singular values of the identity of `ℝ²`,
  `1` is no lower bound for the zero matrix, and `-1` is a lower bound for the singular value
  of the `1 × 1` zero matrix.
* **Left pseudoinverse.** It is the identity on the identity matrix, `(1 0)` (not `(0 1)`)
  on the column `(1, 0)ᵀ`, and `0` on the zero matrix.
-/

@[expose] public section

open Matrix Finset MathlibExt.LinearAlgebra.TensorContraction

namespace MathlibExtTest.LinearAlgebra.TensorContraction

/-! ### Tensors -/

example : tensorApply (fun (_ _ _ : Fin 1) => (1 : ℝ)) !![2] !![2] !![2] 0 0 0 = 8 := by
  simp [tensorApply]
  norm_num

example : tensorApply (fun (_ _ _ : Fin 1) => (1 : ℝ)) !![2] !![2] !![-1] 0 0 0 ≠ 4 := by
  simp [tensorApply]
  norm_num

example : tripleProduct !![(1 : ℝ), 2] !![(1 : ℝ), 2] !![(1 : ℝ), 2] 0 0 0 = 9 := by
  simp [tripleProduct, Fin.sum_univ_two]
  norm_num

example : tripleProduct !![(1 : ℝ), 2] !![(1 : ℝ), 2] !![(1 : ℝ), 2] 0 0 0 ≠ 3 := by
  simp [tripleProduct, Fin.sum_univ_two]
  norm_num

example : tensorEval (fun (_ _ _ : Fin 1) => (1 : ℝ)) ![2] = 8 := by
  simp [tensorEval]
  norm_num

example : tensorEval (fun (_ _ _ : Fin 1) => (1 : ℝ)) ![-1] ≠ 1 := by
  simp [tensorEval]
  norm_num

/-! ### Kronecker products over a finite set -/

example : finsetKron (univ : Finset (Fin 2)) (fun _ => !![(2 : ℝ)]) (fun _ => 0) (fun _ => 0) =
    4 := by
  simp [finsetKron]
  norm_num

example : finsetKron (univ : Finset (Fin 2)) (fun v => if v = 0 then !![(0 : ℝ)] else !![2])
    (fun _ => 0) (fun _ => 0) = 0 := by
  simp only [finsetKron, of_apply]
  exact Finset.prod_eq_zero (i := ⟨0, by simp⟩) (Finset.mem_univ _) (by simp)

/-! ### Singular values and the left pseudoinverse -/

example : IsSingularLowerBound (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 1 :=
  ⟨1, by simp, fun x => by simp⟩

example : ¬ IsSingularLowerBound (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
  rintro ⟨E, -, h⟩
  have := h ![1]
  simp [dotProduct] at this
  norm_num at this

example : IsSingularLowerBound (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 (-1) :=
  ⟨1, by simp, fun x => by simp [Real.sqrt_nonneg]⟩

example : leftPinv (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  simp [leftPinv]

example : leftPinv (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  simp [leftPinv]

example : leftPinv !![(1 : ℝ); 0] = !![1, 0] := by
  have h : (!![(1 : ℝ); 0])ᵀ * !![(1 : ℝ); 0] = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [leftPinv, h, inv_one, Matrix.one_mul]
  ext i j
  fin_cases i
  fin_cases j <;> simp

example : leftPinv !![(1 : ℝ); 0] ≠ !![0, 1] := by
  have h : (!![(1 : ℝ); 0])ᵀ * !![(1 : ℝ); 0] = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [leftPinv, h, inv_one, Matrix.one_mul]
  intro hc
  have := congrFun (congrFun hc 0) 0
  simp at this

end MathlibExtTest.LinearAlgebra.TensorContraction
