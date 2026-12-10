/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.AddCircle.YoungInequality

/-! # Checks for Young's inequality on the circle -/

open MeasureTheory AddCircle ContinuousLinearMap
open scoped Convolution ENNReal NNReal

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local notation "S" => AddCircle (1 : ℝ)
local notation "m" => (haarAddCircle (T := (1 : ℝ)))

-- At p=1, the mass factor is one. Test the fiber at the additive identity.
example (f g : S → ℂ) (hf : Integrable f m) (hg : AEStronglyMeasurable g m) :
    ‖(f ⋆[mul ℂ ℂ, m] g) 0‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ * ‖g (-y)‖ₑ ∂m := by
  simpa using eNorm_convolution_rpow_le (p := (1 : ℝ≥0)) le_rfl hf hg 0

-- The infinite-exponent endpoint gives an essential-supremum estimate for a nonzero kernel.
example (g : S → ℂ) (hg : MemLp g ∞ m) :
    eLpNorm ((fun _ : S ↦ (1 : ℂ)) ⋆[mul ℂ ℂ, m] g) ∞ m ≤ eLpNorm g ∞ m := by
  have h1 : eLpNorm (fun _ : S ↦ (1 : ℂ)) 1 m = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm aestronglyMeasurable_const]; simp
  simpa only [h1, one_mul] using
    eLpNorm_convolution_circle_le (p := ∞) (by simp) (integrable_const (1 : ℂ)) hg

-- L² is preserved, and for a zero signal the output has zero norm.
example (f : S → ℂ) (hf : Integrable f m) :
    MemLp (f ⋆[mul ℂ ℂ, m] (0 : S → ℂ)) 2 m ∧ lpNorm (f ⋆[mul ℂ ℂ, m] (0 : S → ℂ)) 2 m = 0 := by
  obtain ⟨hm, hb⟩ := memLp_convolution_circle (p := 2) (by norm_num) hf (MemLp.zero (ε := ℂ))
  exact ⟨hm, le_antisymm (by simpa only [lpNorm_zero, mul_zero] using hb) lpNorm_nonneg⟩
