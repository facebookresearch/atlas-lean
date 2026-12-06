/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Field

/-!
# Coordinate ranges under a least-squares residual bound

For an invertible real matrix `A`, a vector `b` and `ε ≥ 0`, the values of the coordinate `x i` over
all `x` with `‖A x - b‖² ≤ ε²` form the closed interval centred at `(A⁻¹ b) i` with radius
`ε * ‖row i of A⁻¹‖`. The bound is Cauchy–Schwarz applied to `x i - (A⁻¹ b) i = ∑ j, A⁻¹ i j r j`
with residual `r = A x - b`; the endpoints are attained by residuals along the `i`-th row of `A⁻¹`.
-/

@[expose] public section

open Finset

namespace Matrix

/-- For invertible `A` and `ε ≥ 0`, the `i`-th coordinates of the vectors `x` with
`‖A x - b‖² ≤ ε²`, the squared Euclidean norm of the residual, fill the closed interval
`[(A⁻¹ b) i - ε ‖(A⁻¹) i‖, (A⁻¹ b) i + ε ‖(A⁻¹) i‖]`, where `‖(A⁻¹) i‖` is the Euclidean
norm of the `i`-th row of `A⁻¹`; the interval has radius zero when `ε = 0`. -/
theorem exists_residual_le_apply_eq_iff_mem_Icc {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0)
    (b : Fin n → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (i : Fin n) :
    ∀ y : ℝ,
      (∃ x : Fin n → ℝ,
        ∑ j : Fin n, (A.mulVec x j - b j) ^ 2 ≤ ε ^ 2 ∧ x i = y) ↔
      y ∈ Set.Icc
        ((A⁻¹.mulVec b) i - Real.sqrt (∑ j : Fin n, (A⁻¹ i j) ^ 2) * ε)
        ((A⁻¹.mulVec b) i + Real.sqrt (∑ j : Fin n, (A⁻¹ i j) ^ 2) * ε) := by
  intro y
  set S := ∑ j : Fin n, (A⁻¹ i j) ^ 2
  set c := (A⁻¹.mulVec b) i
  have hS_nn : 0 ≤ S := sum_nonneg (fun j _ => sq_nonneg _)
  have hAinv_mul : A * A⁻¹ = 1 := mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)
  have hAinv_mul' : A⁻¹ * A = 1 := nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  have hsqrt_eps_nn : 0 ≤ Real.sqrt S * ε := mul_nonneg (Real.sqrt_nonneg _) hε
  constructor
  · rintro ⟨x, hresid, hxi⟩
    rw [Set.mem_Icc]
    have hx_recover : x = A⁻¹.mulVec (A.mulVec x) := by
      rw [mulVec_mulVec, hAinv_mul', one_mulVec]
    have hxi_diff : x i - c = ∑ j : Fin n, A⁻¹ i j * (A.mulVec x j - b j) := by
      conv_lhs => rw [hx_recover]
      simp [mulVec, dotProduct, mul_sub, sum_sub_distrib, c]
    have hCS := sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A⁻¹ i j) (fun j => A.mulVec x j - b j)
    have hsq_bound : (x i - c) ^ 2 ≤ S * ε ^ 2 := by
      calc (x i - c) ^ 2 = (∑ j, A⁻¹ i j * (A.mulVec x j - b j)) ^ 2 := by rw [hxi_diff]
        _ ≤ (∑ j, (A⁻¹ i j) ^ 2) * (∑ j, (A.mulVec x j - b j) ^ 2) := hCS
        _ ≤ S * ε ^ 2 := by apply mul_le_mul_of_nonneg_left hresid hS_nn
    have habs : |y - c| ≤ Real.sqrt S * ε := by
      rw [← hxi]
      have h1 : |x i - c| ≤ Real.sqrt (S * ε ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq_bound
      have h2 : Real.sqrt (S * ε ^ 2) = Real.sqrt S * ε := by
        rw [Real.sqrt_mul hS_nn, Real.sqrt_sq_eq_abs, abs_of_nonneg hε]
      linarith
    rw [abs_le] at habs
    constructor <;> linarith
  · intro hmem
    rw [Set.mem_Icc] at hmem
    obtain ⟨hlo, hhi⟩ := hmem
    have habs : (y - c) ^ 2 ≤ S * ε ^ 2 := by
      have h2 : y - c ≤ Real.sqrt S * ε := by linarith
      have h4 : (y - c) ^ 2 ≤ (Real.sqrt S * ε) ^ 2 := sq_le_sq' (by linarith) h2
      calc (y - c) ^ 2 ≤ (Real.sqrt S * ε) ^ 2 := h4
        _ = Real.sqrt S ^ 2 * ε ^ 2 := by ring
        _ = S * ε ^ 2 := by rw [Real.sq_sqrt hS_nn]
    by_cases hS0 : S = 0
    · have hsqrt0 : Real.sqrt S * ε = 0 := by rw [hS0]; simp
      have hy_eq_c : y = c := by linarith
      refine ⟨A⁻¹.mulVec b, ?_, hy_eq_c.symm ▸ rfl⟩
      have h1 : A.mulVec (A⁻¹.mulVec b) = b := by
        rw [mulVec_mulVec, hAinv_mul, one_mulVec]
      simp [h1, sq_nonneg]
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      set r : Fin n → ℝ := fun j => (y - c) * A⁻¹ i j / S
      set x := A⁻¹.mulVec (b + r)
      refine ⟨x, ?_, ?_⟩
      · have hAx : A.mulVec x = b + r := by
          simp only [x]
          rw [mulVec_mulVec, hAinv_mul, one_mulVec]
        simp_rw [hAx, Pi.add_apply, add_sub_cancel_left]
        have hr_sq : ∑ j : Fin n, (r j) ^ 2 = (y - c) ^ 2 / S := by
          simp only [r]
          have heq : ∀ j, ((y - c) * A⁻¹ i j / S) ^ 2 = (y - c) ^ 2 * (A⁻¹ i j) ^ 2 / S ^ 2 := by
            intro j; ring
          simp_rw [heq, ← sum_div, ← mul_sum]
          rw [show ∑ x : Fin n, A⁻¹ i x ^ 2 = S from rfl]
          field_simp
        rw [hr_sq]
        rwa [div_le_iff₀ hS_pos, mul_comm]
      · change (A⁻¹.mulVec (b + r)) i = y
        simp only [mulVec, dotProduct, Pi.add_apply, mul_add, sum_add_distrib]
        suffices h : ∑ j : Fin n, A⁻¹ i j * r j = y - c by
          have hc_def : c = ∑ j : Fin n, A⁻¹ i j * b j := by
            simp [c, mulVec, dotProduct]
          linarith
        simp only [r]
        have : ∀ j, A⁻¹ i j * ((y - c) * A⁻¹ i j / S) = (y - c) * (A⁻¹ i j) ^ 2 / S := by
          intro j; ring
        simp_rw [this, ← sum_div, ← mul_sum]
        rw [show ∑ x : Fin n, A⁻¹ i x ^ 2 = S from rfl]
        exact mul_div_cancel_of_imp (fun h => absurd h hS0)
end Matrix
