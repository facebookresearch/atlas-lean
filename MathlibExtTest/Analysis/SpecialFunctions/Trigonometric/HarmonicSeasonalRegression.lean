/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Trigonometric.HarmonicSeasonalRegression

/-! # Tests for `MathlibExt.Analysis.SpecialFunctions.Trigonometric.HarmonicSeasonalRegression` -/

namespace MathlibExtTest.HarmonicSeasonalRegression

open Real Set

/-- The definition at `t = 0`: `3 cos 0 + 4 sin 0 + cos 0 + 2 sin 0 = 4`. -/
example (ω : ℝ) : seasonalComponent ω 3 4 1 2 0 = 4 := by
  norm_num [seasonalComponent]

/-- With `b = 3` and `c = 4` the annual harmonic takes exactly the values in `[-5, 5]`, since
`√(3² + 4²) = 5`. -/
example {ω : ℝ} (hω : ω ≠ 0) :
    range (fun t ↦ 3 * cos (ω * t) + 4 * sin (ω * t)) = Icc (-5) 5 := by
  rw [(seasonalComponent_spec hω 3 4 0 0).2.1,
    show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, sqrt_sq (by norm_num)]

/-- Non-vacuity of the peak timing: with `ω = 1`, `b = 0` and `c = 1` the annual harmonic is
`sin t`, with `A₁ = 1` and `φ₁ = arg i = π / 2`, and it equals `1` exactly at
`t ≡ π / 2 (mod 2π)`. -/
example (t : ℝ) :
    0 * cos (1 * t) + 1 * sin (1 * t) = 1 ↔ ∃ n : ℤ, t = π / 2 + n * (2 * π) := by
  have h := (seasonalComponent_spec one_ne_zero 0 1 0 0).2.2.2.2.1 (Or.inr one_ne_zero) t
  have hI : Complex.arg ⟨0, 1⟩ = π / 2 := Complex.arg_I
  rw [hI] at h
  simpa using h

/-- The relative amplitudes do not change when the coefficients `3, 4, 1, 0` and the mean `10`
are doubled. -/
example :
    √((2 * 3) ^ 2 + (2 * 4) ^ 2) / (2 * 10) = √(3 ^ 2 + 4 ^ 2) / 10 ∧
      √((2 * 1) ^ 2 + (2 * 0) ^ 2) / (2 * 10) = √(1 ^ 2 + 0 ^ 2) / 10 :=
  (seasonalComponent_spec one_ne_zero 3 4 1 0).2.2.2.1 2 10 two_pos

/-- A purely annual pattern (`d = e = 0`) has ratio `0`. -/
example (b c : ℝ) : √(0 ^ 2 + 0 ^ 2) / (√(b ^ 2 + c ^ 2) + √(0 ^ 2 + 0 ^ 2)) = 0 :=
  (seasonalComponent_spec one_ne_zero b c 0 0).2.2.2.2.2.2.1 rfl rfl

/-- For `b = 1`, `c = 0`, `d = 3` and `e = 0`, so that `A₁ = √(1² + 0²)` and `A₂ = √(3² + 0²)`,
the ratio `A₂ / (A₁ + A₂)` lies in `[0, 1]` and is at least `1 - A₁ / A₂`. -/
example :
    (0 ≤ √(3 ^ 2 + 0 ^ 2) / (√(1 ^ 2 + 0 ^ 2) + √(3 ^ 2 + 0 ^ 2)) ∧
      √(3 ^ 2 + 0 ^ 2) / (√(1 ^ 2 + 0 ^ 2) + √(3 ^ 2 + 0 ^ 2)) ≤ 1) ∧
    1 - √(1 ^ 2 + 0 ^ 2) / √(3 ^ 2 + 0 ^ 2) ≤
      √(3 ^ 2 + 0 ^ 2) / (√(1 ^ 2 + 0 ^ 2) + √(3 ^ 2 + 0 ^ 2)) := by
  have h := seasonalComponent_spec one_ne_zero 1 0 3 0
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1 (Or.inl three_ne_zero)⟩

/-- Non-vacuity of the purely semi-annual case: with `ω = 1`, `b = c = 0`, `d = 1` and `e = 0`
the ratio is `1` and the seasonal component `cos (2 t)` equals its maximum `1` exactly at
`t ≡ 0 (mod π)`, twice in each period `2π`. -/
example :
    √(1 ^ 2 + 0 ^ 2) / (√(0 ^ 2 + 0 ^ 2) + √(1 ^ 2 + 0 ^ 2)) = 1 ∧
      ∀ t, (seasonalComponent 1 0 0 1 0 t = 1 ↔ ∃ n : ℤ, t = n * π) := by
  obtain ⟨h₁, h₂⟩ :=
    (seasonalComponent_spec one_ne_zero 0 0 1 0).2.2.2.2.2.2.2.2 rfl rfl (Or.inl one_ne_zero)
  have h₀ : Complex.arg ⟨1, 0⟩ = 0 := Complex.arg_one
  refine ⟨h₁, fun t ↦ ?_⟩
  simpa [h₀] using h₂ t

/-- The peak timing needs `b ≠ 0` or `c ≠ 0`: with `b = c = 0` the annual harmonic is `0`, which
is `√(0² + 0²)`, at `t = π`, but `π ≠ 0 / 1 + n · 2π` for every integer `n`. -/
example :
    0 * cos (1 * π) + 0 * sin (1 * π) = √(0 ^ 2 + 0 ^ 2) ∧
      ¬∃ n : ℤ, π = Complex.arg ⟨0, 0⟩ / 1 + n * (2 * π / 1) := by
  refine ⟨by simp, ?_⟩
  rintro ⟨n, hn⟩
  have h₀ : Complex.arg ⟨0, 0⟩ = 0 := Complex.arg_zero
  rw [h₀] at hn
  have h : (1 : ℝ) = n * 2 := by nlinarith [pi_pos]
  have h' : (1 : ℤ) = n * 2 := by exact_mod_cast h
  omega

/-- The amplitudes need `ω ≠ 0`: with `ω = 0`, `b = 1` and `c = 0` the annual harmonic is the
constant `1`, whose range is not `[-1, 1]`. -/
example : range (fun t : ℝ ↦ 1 * cos (0 * t) + 0 * sin (0 * t)) ≠ Icc (-1) 1 := by
  intro h
  have hm : (-1 : ℝ) ∈ range (fun t : ℝ ↦ 1 * cos (0 * t) + 0 * sin (0 * t)) := by
    rw [h]
    exact ⟨le_rfl, by norm_num⟩
  obtain ⟨t, ht⟩ := hm
  norm_num at ht

end MathlibExtTest.HarmonicSeasonalRegression
