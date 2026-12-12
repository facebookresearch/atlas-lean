/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Arcsine
import Mathlib.Tactic

/-!
# Tests for the arcsine distribution

The arcsine density is `2 / π` at `1/2` and `0` at `2`. The distribution function is
`(2 / π) arcsin √x` on `(0, 1)`: it is `(2 / π) (π / 6) = 1/3` at `1/4`, `(2 / π) (π / 4) = 1/2`
at `1/2` and `(2 / π) (π / 3) = 2/3` at `3/4`, so the interval `(1/4, 3/4]` has probability
`2/3 - 1/3 = 1/3`. It is `0` at `-1` and `1` at `2`, the whole line has probability `1`, and the
complement of `(0, 1)` has probability `0`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Real Set ProbabilityTheory

namespace MathlibExtTest.Probability.Distributions.Arcsine

/-- The arcsine density at `1/2` is `2 / π`. -/
example : arcsinePDFReal (1 / 2) = 2 / π := arcsinePDFReal_shape.2.2.2.1

/-- The arcsine density vanishes at `2`, outside `(0, 1)`. -/
example : arcsinePDFReal 2 = 0 := by norm_num [arcsinePDFReal]

private theorem arcsin_sqrt_one_fourth : arcsin √(1 / 4 : ℝ) = π / 6 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    ← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]

private theorem arcsin_sqrt_one_half : arcsin √(1 / 2 : ℝ) = π / 4 := by
  have h : (1 / 2 : ℝ) = (√2 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h, Real.sqrt_sq (by positivity), ← Real.sin_pi_div_four,
    Real.arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]

private theorem arcsin_sqrt_three_fourths : arcsin √(3 / 4 : ℝ) = π / 3 := by
  have h : (3 / 4 : ℝ) = (√3 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h, Real.sqrt_sq (by positivity), ← Real.sin_pi_div_three,
    Real.arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]

private theorem cdf_one_fourth : cdf arcsineMeasure (1 / 4) = 1 / 3 := by
  have h0 : ¬(1 / 4 : ℝ) ≤ 0 := by norm_num
  have h1 : (1 / 4 : ℝ) < 1 := by norm_num
  rw [cdf_arcsineMeasure]
  simp only [h0, h1, ↓reduceIte]
  rw [arcsin_sqrt_one_fourth]
  field_simp
  ring

private theorem cdf_three_fourths : cdf arcsineMeasure (3 / 4) = 2 / 3 := by
  have h0 : ¬(3 / 4 : ℝ) ≤ 0 := by norm_num
  have h1 : (3 / 4 : ℝ) < 1 := by norm_num
  rw [cdf_arcsineMeasure]
  simp only [h0, h1, ↓reduceIte]
  rw [arcsin_sqrt_three_fourths]
  field_simp

/-- The distribution function at `1/4` is `1/3`. -/
example : cdf arcsineMeasure (1 / 4) = 1 / 3 := cdf_one_fourth

/-- The distribution function at `1/2` is `1/2`: the law is symmetric about `1/2`. -/
example : cdf arcsineMeasure (1 / 2) = 1 / 2 := by
  have h0 : ¬(1 / 2 : ℝ) ≤ 0 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  rw [cdf_arcsineMeasure]
  simp only [h0, h1, ↓reduceIte]
  rw [arcsin_sqrt_one_half]
  field_simp
  ring

/-- The distribution function at `3/4` is `2/3`. -/
example : cdf arcsineMeasure (3 / 4) = 2 / 3 := cdf_three_fourths

/-- The interval `(1/4, 3/4]` has probability `1/3`. -/
example : arcsineMeasure (Ioc (1 / 4) (3 / 4)) = ENNReal.ofReal (1 / 3) := by
  rw [← measure_cdf arcsineMeasure, StieltjesFunction.measure_Ioc, cdf_one_fourth,
    cdf_three_fourths]
  norm_num

/-- The distribution function vanishes at `-1`. -/
example : cdf arcsineMeasure (-1) = 0 := by
  rw [cdf_arcsineMeasure]
  norm_num

/-- The distribution function is `1` at `2`. -/
example : cdf arcsineMeasure 2 = 1 := by
  rw [cdf_arcsineMeasure]
  norm_num

/-- The whole line has probability `1`. -/
example : arcsineMeasure univ = 1 := measure_univ

/-- The arcsine distribution gives the complement of `(0, 1)` measure zero. -/
example : arcsineMeasure (Ioo (0 : ℝ) 1)ᶜ = 0 := ae_mem_Ioo_arcsineMeasure

/-- The density integrates to `1`. -/
example : ∫ x, arcsinePDFReal x = 1 := integral_arcsinePDFReal

end MathlibExtTest.Probability.Distributions.Arcsine
