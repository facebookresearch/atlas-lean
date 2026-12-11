/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Nonsingularity of the Gaussian kernel matrix on consecutive integers

For `0 < q < 1`, the `(2n+1) × (2n+1)` matrix `(q^((i - j)²))` (the Gaussian kernel on `2n+1` consecutive
integers) is nonsingular.

## Main declarations

* `Matrix.det_of_pow_sub_sq_ne_zero`
-/

@[expose] public section

open Matrix Finset

namespace Matrix

/-- For `0 < q < 1`, `det (q ^ ((i - j)²))_{i, j < 2n + 1} ≠ 0`. -/
theorem det_of_pow_sub_sq_ne_zero (n : ℕ) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (Matrix.of fun (i j : Fin (2 * n + 1)) =>
      q ^ (((i : ℤ) - (j : ℤ)) ^ 2).toNat).det ≠ 0 := by
  set N := 2 * n + 1
  set d : Fin N → ℝ := fun i => q ^ ((i : ℕ) ^ 2)
  set v : Fin N → ℝ := fun i => q⁻¹ ^ (2 * (i : ℕ))
  have hqne : q ≠ 0 := ne_of_gt hq0
  have entry_eq : ∀ (i j : Fin N),
      q ^ (((i : ℤ) - (j : ℤ)) ^ 2).toNat =
      d i * (v i) ^ (j : ℕ) * d j := by
    intro i j
    simp only [d, v]
    rw [← pow_mul, inv_pow]
    have h_le : 2 * (i : ℕ) * (j : ℕ) ≤ (i : ℕ) ^ 2 + (j : ℕ) ^ 2 := by
      nlinarith [sq_nonneg ((i : ℕ) - (j : ℕ) : ℤ)]
    have h_exp : (((i : ℤ) - (j : ℤ)) ^ 2).toNat = (i : ℕ) ^ 2 + (j : ℕ) ^ 2 - 2 * (i : ℕ) * (j : ℕ) := by
      have h : ((((i : ℤ) - (j : ℤ)) ^ 2).toNat : ℤ) =
               (((i : ℕ) ^ 2 + (j : ℕ) ^ 2 - 2 * (i : ℕ) * (j : ℕ) : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (sq_nonneg _), Nat.cast_sub h_le]
        push_cast; ring
      exact_mod_cast h
    rw [h_exp, pow_sub₀ q hqne h_le, pow_add]
    ring
  have hA : (Matrix.of fun (i j : Fin N) =>
      q ^ (((i : ℤ) - (j : ℤ)) ^ 2).toNat) =
      Matrix.diagonal d * Matrix.vandermonde v * Matrix.diagonal d := by
    ext i j
    simp only [of_apply, Matrix.mul_apply, diagonal_apply, vandermonde_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_eq',
      mul_ite, mul_zero, ite_mul, zero_mul]
    exact entry_eq i j
  have hdet : (Matrix.of fun (i j : Fin N) =>
      q ^ (((i : ℤ) - (j : ℤ)) ^ 2).toNat).det =
      (∏ i, d i) * (vandermonde v).det * (∏ i, d i) := by
    rw [hA, det_mul, det_mul, det_diagonal]
  rw [hdet]
  apply mul_ne_zero (mul_ne_zero _ _) _
  · exact prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ hqne)
  · rw [det_vandermonde_ne_zero_iff]
    intro a b hab
    simp only [v] at hab
    have hqi_pos : (0 : ℝ) < q⁻¹ := inv_pos.mpr hq0
    have hqi_ne_one : q⁻¹ ≠ 1 := by intro h; linarith [inv_eq_one.mp h]
    have h2 : 2 * (a : ℕ) = 2 * (b : ℕ) :=
      pow_right_injective₀ hqi_pos hqi_ne_one hab
    exact Fin.ext (by omega)
  · exact prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ hqne)

end Matrix
