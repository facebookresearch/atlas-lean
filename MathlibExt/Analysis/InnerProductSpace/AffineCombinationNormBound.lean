/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# A minimal-norm vertex among affine combinations

Let `e 0, …, e t` be vectors in a real inner product space with `⟪e t, e i⟫ = ‖e t‖²` for every `i`, i.e.
`e t` is orthogonal to every `e i - e t`. Then `e t` has the least norm among all affine combinations
`∑ ζ i • e i` (`∑ ζ i = 1`).

## Main declarations

* `inner_self_le_inner_sum_smul_of_inner_last_eq`
-/

@[expose] public section

open scoped BigOperators

/-- In a real inner product space, if `⟪e (last t), e i⟫ = ⟪e (last t), e (last t)⟫` for all
`i`, then every affine combination `v = ∑ ζ i • e i` (`∑ ζ i = 1`) satisfies
`⟪e (last t), e (last t)⟫ ≤ ⟪v, v⟫`. -/
theorem inner_self_le_inner_sum_smul_of_inner_last_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℕ) (e : Fin (t + 1) → E)
    (hband : ∀ i : Fin (t + 1),
      inner ℝ (e (Fin.last t)) (e i) =
        inner ℝ (e (Fin.last t)) (e (Fin.last t))) :
    ∀ ζ : Fin (t + 1) → ℝ,
      (∑ i, ζ i = 1) →
        inner ℝ (e (Fin.last t)) (e (Fin.last t)) ≤
          inner ℝ (∑ i, ζ i • e i) (∑ i, ζ i • e i) := by
  intro ζ hζ
  let last : Fin (t + 1) := Fin.last t
  let w : E := ∑ i, ζ i • e i
  have hband' (i : Fin (t + 1)) :
      inner ℝ (e last) (e i) = inner ℝ (e last) (e last) := by
    simpa [last] using hband i
  have hcross : inner ℝ (e last) w = inner ℝ (e last) (e last) := by
    calc
      inner ℝ (e last) w =
          ∑ i, ζ i * inner ℝ (e last) (e i) := by
            simp only [w, inner_sum, inner_smul_right]
      _ = ∑ i, ζ i * inner ℝ (e last) (e last) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hband' i]
      _ = (∑ i, ζ i) * inner ℝ (e last) (e last) := by
            rw [Finset.sum_mul]
      _ = inner ℝ (e last) (e last) := by
            rw [hζ, one_mul]
  have horth : inner ℝ (e last) (w - e last) = 0 := by
    rw [inner_sub_right, hcross, sub_self]
  have horth' : inner ℝ (w - e last) (e last) = 0 := by
    rw [real_inner_comm]
    exact horth
  have hnonneg : 0 ≤ inner ℝ (w - e last) (w - e last) := by
    rw [real_inner_self_eq_norm_sq]
    positivity
  have hw : w = e last + (w - e last) := by
    abel
  change inner ℝ (e last) (e last) ≤ inner ℝ w w
  calc
    inner ℝ (e last) (e last) ≤
        inner ℝ (e last) (e last) +
          inner ℝ (w - e last) (w - e last) := by
            linarith
    _ = inner ℝ (e last + (w - e last)) (e last + (w - e last)) := by
          symm
          simp only [inner_add_left, inner_add_right, horth, horth',
            add_zero, zero_add]
    _ = inner ℝ w w := by
          rw [← hw]
