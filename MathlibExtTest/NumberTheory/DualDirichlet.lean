/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DualDirichlet

-- For two coefficients the error is quadratic in the side length, not linear.
example (α : Fin 2 → ℝ) : ∃ b : Fin 2 → ℤ, b ≠ 0 ∧ (∀ i, |b i| ≤ 3) ∧
    ∃ p : ℤ, |(∑ i, b i * α i) - p| < 1 / 9 := by
  have h := Real.exists_int_vector_abs_linearForm_sub_lt (d := 2) (Q := 3)
    (by decide) (by decide) α
  norm_num at h ⊢
  exact h
