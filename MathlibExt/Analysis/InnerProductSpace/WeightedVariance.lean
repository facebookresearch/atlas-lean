/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Nonnegativity of weighted variance in inner product spaces

For nonnegative weights `w` summing to `1` and vectors `v i` in a real inner product space,
`∑ i j, w i * w j * ⟪v i, v j⟫ ≤ ∑ i, w i * ⟪v i, v i⟫`, i.e. `‖∑ i, w i • v i‖ ^ 2 ≤
∑ i, w i * ‖v i‖ ^ 2` (the weighted variance `∑ w i ‖v i - m‖ ^ 2` is nonnegative).

## Main results

* `sum_sum_mul_inner_le_sum_mul_inner_self`
-/

@[expose] public section

/-- For a finite real family and nonnegative weights summing to `1`,
`∑ i, ∑ j, w i * w j * ⟪v i, v j⟫ - ∑ i, w i * ⟪v i, v i⟫ ≤ 0`. -/
theorem sum_sum_mul_inner_le_sum_mul_inner_self
    {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ι → ℝ) (v : ι → E)
    (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) :
    (∑ i, ∑ j, w i * w j * inner ℝ (v i) (v j)) -
        ∑ i, w i * inner ℝ (v i) (v i) ≤ 0 := by
  classical
  let m : E := ∑ i, w i • v i
  have hpoint (i : ι) :
      2 * inner ℝ m (v i) ≤
        inner ℝ m m + inner ℝ (v i) (v i) := by
    have hnonneg : 0 ≤ inner ℝ (v i - m) (v i - m) := by
      rw [real_inner_self_eq_norm_sq]
      positivity
    have hsym : inner ℝ (v i) m = inner ℝ m (v i) :=
      real_inner_comm _ _
    simp only [inner_sub_left, inner_sub_right] at hnonneg
    linarith
  have hm :
      (∑ i, w i * inner ℝ m (v i)) = inner ℝ m m := by
    calc
      (∑ i, w i * inner ℝ m (v i)) =
          ∑ i, inner ℝ m (w i • v i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [real_inner_smul_right]
      _ = inner ℝ m (∑ i, w i • v i) := by
            rw [inner_sum]
      _ = inner ℝ m m := by rfl
  have hsum :
      (∑ i, w i * (2 * inner ℝ m (v i))) ≤
        ∑ i, w i * (inner ℝ m m + inner ℝ (v i) (v i)) := by
    exact Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (hpoint i) (hw_nonneg i))
  have hleft :
      (∑ i, w i * (2 * inner ℝ m (v i))) =
        2 * inner ℝ m m := by
    calc
      (∑ i, w i * (2 * inner ℝ m (v i))) =
          2 * (∑ i, w i * inner ℝ m (v i)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 2 * inner ℝ m m := by rw [hm]
  have hright :
      (∑ i, w i * (inner ℝ m m + inner ℝ (v i) (v i))) =
        inner ℝ m m + ∑ i, w i * inner ℝ (v i) (v i) := by
    calc
      (∑ i, w i * (inner ℝ m m + inner ℝ (v i) (v i))) =
          ∑ i, (w i * inner ℝ m m +
            w i * inner ℝ (v i) (v i)) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = (∑ i, w i * inner ℝ m m) +
            ∑ i, w i * inner ℝ (v i) (v i) := by
              rw [Finset.sum_add_distrib]
      _ = (∑ i, w i) * inner ℝ m m +
            ∑ i, w i * inner ℝ (v i) (v i) := by
              rw [Finset.sum_mul]
      _ = inner ℝ m m +
            ∑ i, w i * inner ℝ (v i) (v i) := by
              simp [hw_sum]
  have hinner :
      inner ℝ m m ≤ ∑ i, w i * inner ℝ (v i) (v i) := by
    rw [hleft, hright] at hsum
    linarith
  have hrow (i : ι) :
      (∑ j, w i * w j * inner ℝ (v i) (v j)) =
        w i * inner ℝ (v i) m := by
    calc
      (∑ j, w i * w j * inner ℝ (v i) (v j)) =
          w i * (∑ j, w j * inner ℝ (v i) (v j)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = w i * (∑ j, inner ℝ (v i) (w j • v j)) := by
            apply congrArg (fun z : ℝ => w i * z)
            apply Finset.sum_congr rfl
            intro j hj
            rw [real_inner_smul_right]
      _ = w i * inner ℝ (v i) m := by
            change w i * (∑ j, inner ℝ (v i) (w j • v j)) =
              w i * inner ℝ (v i) (∑ j, w j • v j)
            rw [inner_sum]
  have hquad :
      (∑ i, ∑ j, w i * w j * inner ℝ (v i) (v j)) =
        inner ℝ m m := by
    calc
      (∑ i, ∑ j, w i * w j * inner ℝ (v i) (v j)) =
          ∑ i, w i * inner ℝ (v i) m := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hrow i
      _ = ∑ i, w i * inner ℝ m (v i) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact congrArg (fun z : ℝ => w i * z)
              (real_inner_comm m (v i))
      _ = inner ℝ m m := hm
  rw [hquad]
  linarith
