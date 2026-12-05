/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Negativity of saddle-point quadratic forms

Let `d : Fin n → ℝ`, `e : Fin m → ℝ` with `e > 0`, and `P` an `n × m` matrix. If
`¼ ∑ⱼ (Pᵀx)ⱼ² / eⱼ < ∑ᵢ dᵢ xᵢ²` for every `x ≠ 0`, then the saddle-point form
`-∑ dᵢ xᵢ² + ∑ⱼ (Pᵀx)ⱼ yⱼ - ∑ eⱼ yⱼ²` is negative for every `(x, y) ≠ 0`: completing the square in
each `yⱼ` bounds the form by `¼ ∑ⱼ (Pᵀx)ⱼ² / eⱼ - ∑ dᵢ xᵢ²`.
-/

@[expose] public section

namespace Matrix

/-- If `¼ ∑ⱼ (Pᵀx)ⱼ² / eⱼ < ∑ᵢ dᵢ xᵢ²` for all `x ≠ 0` and `e > 0`, the saddle-point form
`-∑ dᵢ xᵢ² + ∑ⱼ (Pᵀx)ⱼ yⱼ - ∑ eⱼ yⱼ²` is negative definite. -/
theorem saddle_quadratic_form_neg
    {n m : ℕ}
    (d : Fin n → ℝ)
    (e : Fin m → ℝ)
    (P : Matrix (Fin n) (Fin m) ℝ)
    (he : ∀ j, 0 < e j)
    (hd : ∀ x : Fin n → ℝ, x ≠ 0 →
      (1 / 4 : ℝ) * ∑ j, (∑ i, P i j * x i) ^ 2 / e j <
        ∑ i, d i * x i ^ 2) :
    ∀ (x : Fin n → ℝ) (y : Fin m → ℝ),
      x ≠ 0 ∨ y ≠ 0 →
      -∑ i, d i * x i ^ 2
        + ∑ j, (∑ i, P i j * x i) * y j
        - ∑ j, e j * y j ^ 2 < 0 := by
  intro x y hxy
  classical
  let a : Fin m → ℝ := fun j => ∑ i, P i j * x i
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by
      intro hy0
      exact hxy.elim (fun hxn => hxn hx) (fun hyn => hyn hy0)
    have hex : ∃ j, y j ≠ 0 := by
      by_contra h
      apply hy
      funext j
      by_contra hj
      exact h ⟨j, hj⟩
    rcases hex with ⟨j, hj⟩
    have hterm : 0 < e j * y j ^ 2 := by
      rw [pow_two]
      exact mul_pos (he j) (mul_self_pos.mpr hj)
    have hsum : 0 < ∑ k : Fin m, e k * y k ^ 2 := by
      apply Finset.sum_pos'
      · intro k hk
        exact mul_nonneg (le_of_lt (he k)) (sq_nonneg (y k))
      · exact ⟨j, Finset.mem_univ j, hterm⟩
    rw [hx]
    simpa using (neg_lt_zero.mpr hsum)
  · have hdom :
        (1 / 4 : ℝ) * ∑ j, (a j) ^ 2 / e j <
          ∑ i, d i * x i ^ 2 := by
      simpa [a] using hd x hx
    have hcross (j : Fin m) :
        a j * y j - e j * y j ^ 2 ≤
          (1 / 4 : ℝ) * (a j) ^ 2 / e j := by
      apply (le_div_iff₀ (he j)).2
      nlinarith [sq_nonneg (2 * e j * y j - a j)]
    have hsum :
        (∑ j, a j * y j) - ∑ j, e j * y j ^ 2 ≤
          (1 / 4 : ℝ) * ∑ j, (a j) ^ 2 / e j := by
      calc
        (∑ j, a j * y j) - ∑ j, e j * y j ^ 2 =
            ∑ j, (a j * y j - e j * y j ^ 2) := by
              rw [Finset.sum_sub_distrib]
        _ ≤ ∑ j, (1 / 4 : ℝ) * (a j) ^ 2 / e j :=
          Finset.sum_le_sum fun j _ => hcross j
        _ = (1 / 4 : ℝ) * ∑ j, (a j) ^ 2 / e j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
    change
      -(∑ i, d i * x i ^ 2) + (∑ j, a j * y j) -
        (∑ j, e j * y j ^ 2) < 0
    nlinarith

end Matrix
