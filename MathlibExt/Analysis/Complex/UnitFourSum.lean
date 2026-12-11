/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic

/-!
# Four unit complex numbers summing to zero

Unit complex numbers `z₁`, `z₂`, `z₃` satisfy `1 + z₁ + z₂ + z₃ = 0` if and only if they split
into two cancelling pairs together with `1`: one of the `zᵢ` is `-1` and the other two are negatives
of each other.

## Main results

* `Complex.one_add_add_add_eq_zero_iff`
-/

@[expose] public section

namespace Complex

/-- For `|z₁| = |z₂| = |z₃| = 1` (as `z * star z = 1`), `1 + z₁ + z₂ + z₃ = 0` if and only if some
`zᵢ = -1` and the remaining two are negatives of each other. -/
theorem one_add_add_add_eq_zero_iff
    (z₁ z₂ z₃ : ℂ)
    (h₁ : z₁ * star z₁ = 1)
    (h₂ : z₂ * star z₂ = 1)
    (h₃ : z₃ * star z₃ = 1) :
    1 + z₁ + z₂ + z₃ = 0 ↔
      (z₁ = -1 ∧ z₂ = -z₃) ∨
      (z₂ = -1 ∧ z₁ = -z₃) ∨
      (z₃ = -1 ∧ z₁ = -z₂) := by
  constructor
  · intro h
    have hc : 1 + star z₁ + star z₂ + star z₃ = 0 := by
      simpa using congrArg (fun z : ℂ => star z) h
    have hz₁ : z₁ = -(1 + z₂ + z₃) := by
      linear_combination h
    have hcz₁ : star z₁ = -(1 + star z₂ + star z₃) := by
      linear_combination hc
    have h₁' := h₁
    rw [hcz₁, hz₁] at h₁'
    have hfac : (z₂ + z₃) * (1 + z₂) * (1 + z₃) = 0 := by
      linear_combination (z₂ * z₃) * h₁' - (z₃ + z₂ * z₃ + z₃ ^ 2) * h₂ - (z₂ + z₂ ^ 2 + z₂ *
          z₃) * h₃
    rcases mul_eq_zero.mp hfac with hleft | hz₃
    · rcases mul_eq_zero.mp hleft with hz₂₃ | hz₂
      · left
        constructor
        · linear_combination h - hz₂₃
        · linear_combination hz₂₃
      · right
        left
        constructor
        · linear_combination hz₂
        · linear_combination h - hz₂
    · right
      right
      constructor
      · linear_combination hz₃
      · linear_combination h - hz₃
  · rintro (hcase | hrest)
    · rcases hcase with ⟨hz₁, hz₂₃⟩
      rw [hz₁, hz₂₃]
      ring
    · rcases hrest with hcase | hcase
      · rcases hcase with ⟨hz₂, hz₁₃⟩
        rw [hz₂, hz₁₃]
        ring
      · rcases hcase with ⟨hz₃, hz₁₂⟩
        rw [hz₃, hz₁₂]
        ring

end Complex
