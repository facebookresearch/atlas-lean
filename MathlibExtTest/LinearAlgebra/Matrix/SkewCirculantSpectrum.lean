/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SkewCirculantSpectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests of signed wrapping and odd-frequency eigenvectors

The order-two case distinguishes the first-row convention from its transpose; the signed
order-three shift distinguishes odd-root evaluation from ordinary cyclic convolution. A
nonconstant first row has a repeated eigenvalue in the last example.
-/

open Matrix Polynomial Finset Complex
namespace Matrix.SkewCirculant.Examples

private def skew {n : ℕ} (a : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun i j ↦
  if h : i.val ≤ j.val then a ⟨j.val - i.val, by omega⟩ else -a ⟨n + j.val - i.val, by omega⟩

private def row₂ : Fin 2 → ℂ := ![I, 1]
private def S₂ : Matrix (Fin 2) (Fin 2) ℂ := !![I, 1; -1, I]
private lemma two_matrix : skew row₂ = S₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

-- The public coefficient-basis rotation is transposed, not conjugate-transposed.
example : (NegacyclicRing.rot ((NegacyclicRing.coeffEquiv ℂ 2).symm row₂))ᵀ = S₂ :=
  (diagonalization row₂).1.symm.trans two_matrix

private lemma two_vectors : S₂ *ᵥ ![1, I] = (2 * I) • ![1, I] ∧ S₂ *ᵥ ![1, -I] = 0 := by
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [S₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc, Complex.I_mul_I]
  ring

-- Check the actual product supplied by the theorem: the odd roots are i and -i, in that order.
example : S₂.charpoly = X * (X - C (2 * I)) := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := diagonalization row₂
  have hs : Complex.exp (((Real.pi / (2 : ℕ) : ℝ) : ℂ) * I) = I := by
    norm_num only [Nat.cast_ofNat, Complex.ofReal_div, Complex.ofReal_ofNat, exp_pi_div_two_mul_I]
  change (skew row₂).charpoly = _ at h
  rw [two_matrix] at h
  dsimp only at h
  simp only [hs, Fin.prod_univ_two, Fin.sum_univ_two] at h
  rw [h]
  norm_num [row₂, pow_succ, Complex.I_mul_I, map_add, mul_comm, two_mul]
  rw [map_ofNat]; ring

private def shift : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; -1, 0, 0]
private lemma three_shift : skew ![0, 1, 0] = shift := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [shift, skew]

example : shift ^ 3 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [shift, pow_succ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

private lemma shift_poly : shift.charpoly = X ^ 3 + 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, Matrix.scalar_apply, shift]
  ring

private def repeated : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, -1; 1, 0, 1; -1, 1, 0]
example : skew ![0, 1, -1] = repeated := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [skew, repeated]

example : repeated.charpoly = (X - 1) ^ 2 * (X + 2) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, Matrix.scalar_apply, repeated]
  ring

-- A single coefficient is not wrapped or negated.
example (a : Fin 1 → ℂ) : skew a 0 0 = a 0 := rfl

end Matrix.SkewCirculant.Examples
