/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.RiemannZetaGrowthBounds

/-! Tests for `MathlibExt.NumberTheory.LSeries.RiemannZetaGrowthBounds`. -/

open MetaMathlibExt

namespace RiemannZetaGrowthBoundsTest

#check @exists_norm_riemannZeta_le_rpow
#check @exists_norm_deriv_riemannZeta_le_rpow

/-- On the line `Re s = 1` itself, `|ζ(1 + it)| ≤ C |t|^A` for `|t| ≥ 1`. -/
example : ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ t : ℝ, 1 ≤ |t| →
    ‖riemannZeta (1 + t * Complex.I)‖ ≤ C * |t| ^ A := by
  obtain ⟨C, A, hC, hA, h⟩ := exists_norm_riemannZeta_le_rpow (σ₀ := 1) one_pos 1
  refine ⟨C, A, hC, hA, fun t ht => ?_⟩
  have hre : (1 + t * Complex.I).re = 1 := by simp
  have him : (1 + t * Complex.I).im = t := by simp
  have := h (1 + t * Complex.I) hre.ge hre.le (by rw [him]; exact ht)
  rwa [him] at this

end RiemannZetaGrowthBoundsTest
