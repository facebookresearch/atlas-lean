/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.Sequential.MixtureSPRT
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for the paired Gaussian mixture SPRT

* The likelihood ratio of a pair is `1` at the null effect, and takes the value `e` at a pair
  whose standardized difference is `3/2` under the standardized effect `1`.
* The ratio of the two Gaussian factors does not depend on the common mean (the means `0` and
  `7` give the same ratio).
* On a path with `Λ₂ = 40` and `Λₛ = 0` otherwise, the running p-value is `1` up to time `1`,
  is at most `1/20` from time `2` on, and the level-`1/20` mSPRT has not stopped at time `1`.
* With a point mass at the effect `2`, variance `2` and the pairs `(0, 2)`, the mixture
  likelihood ratio of six pairs is `exp 3 ≥ 20`, so the level-`1/20` mSPRT rejects by time `6`.
* With the arm variance `1/2` the standardization is the identity, and the mixture likelihood
  ratio is the mixture over `H` of the exponential tilts of the sum of the differences.
* Two arms with the common mean `3`, variance `1/2` and a standard normal mixing distribution:
  the mSPRT ever rejects at level `α` with probability at most `α`, the running p-value after
  ten pairs is valid, and the running p-value after three pairs is a function of those pairs.
-/

namespace MathlibExtTest.MixtureSPRT

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal

/-! ## The likelihood ratio of a pair -/

/-- At the null effect `θ = 0` the likelihood ratio of every pair is `1`. -/
example (w : ℝ × ℝ) : pairedContrastLR 1 0 w = 1 := by
  rw [pairedContrastLR_eq_exp one_ne_zero]
  simp

/-- With variance `2` the standardizing factor is `√4 = 2`: the effect `2` and the pair
`(0, 3)` have standardized values `1` and `3/2`, and the likelihood ratio is
`exp (3/2 - 1/2) = e`. -/
example : pairedContrastLR 2 2 (0, 3) = exp 1 := by
  have h : √(2 * ((2 : ℝ≥0) : ℝ)) = 2 := by
    rw [show (2 : ℝ) * ((2 : ℝ≥0) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [pairedContrastLR_eq_exp two_ne_zero, h]
  norm_num

/-- The ratio of the two Gaussian factors is the same for the common means `0` and `7`. -/
example (θ x y : ℝ) :
    gaussianPDFReal (0 - θ / 2) 1 x * gaussianPDFReal (0 + θ / 2) 1 y /
        (gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y) =
      gaussianPDFReal (7 - θ / 2) 1 x * gaussianPDFReal (7 + θ / 2) 1 y /
        (gaussianPDFReal 7 1 x * gaussianPDFReal 7 1 y) := by
  rw [gaussianPDFReal_mul_div_eq_pairedContrastLR one_ne_zero,
    gaussianPDFReal_mul_div_eq_pairedContrastLR one_ne_zero]

/-! ## The running p-value on a path -/

/-- A path whose only nonzero value is `Λ₂ = 40`. -/
noncomputable def spike : ℕ → Unit → ℝ := fun n _ ↦ if n = 2 then 40 else 0

/-- Before any round the running p-value is `1`. -/
example : runningPValue spike 0 () = 1 := by
  simp [runningPValue]

/-- From time `2` on the running p-value is at most `1/20`: the level-`1/20` mSPRT stops at
time `2`, where `Λ₂ = 40 ≥ 20`. -/
example (n : ℕ) (hn : 2 ≤ n) : runningPValue spike n () ≤ 1 / 20 := by
  rw [runningPValue_le_iff spike n () (by norm_num) (by norm_num)]
  exact ⟨2, mem_Icc.2 ⟨by norm_num, hn⟩, by norm_num [spike]⟩

/-- At time `1` the level-`1/20` mSPRT has not stopped, and the running p-value exceeds
`1/20`. -/
example : ¬ runningPValue spike 1 () ≤ 1 / 20 := by
  rw [runningPValue_le_iff spike 1 () (by norm_num) (by norm_num)]
  rintro ⟨s, hs, h⟩
  obtain rfl : s = 1 := by
    have := mem_Icc.1 hs
    omega
  norm_num [spike] at h

/-! ## A rejection on a path with strong evidence -/

/-- With variance `2`, a point mass at the effect `2` and the pairs `(0, 2)`, whose standardized
difference is `1` under the standardized effect `1`, the mixture likelihood ratio of the first
`6` pairs is `exp 3`. -/
theorem pairedMixtureLR_dirac_six :
    pairedMixtureLR 2 (Measure.dirac 2) 6 (fun _ ↦ ((0 : ℝ), (2 : ℝ))) = exp 3 := by
  have h : √(2 * ((2 : ℝ≥0) : ℝ)) = 2 := by
    rw [show (2 : ℝ) * ((2 : ℝ≥0) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [pairedMixtureLR, integral_dirac, prod_pairedContrastLR two_ne_zero, h]
  norm_num

/-- On these pairs the level-`1/20` mSPRT has stopped by time `6`: `exp 3 ≥ 20`, so the running
p-value is at most `1/20`. -/
example :
    runningPValue (pairedMixtureLR 2 (Measure.dirac 2)) 6 (fun _ ↦ ((0 : ℝ), (2 : ℝ))) ≤
      1 / 20 := by
  rw [runningPValue_le_iff _ 6 _ (by norm_num) (by norm_num)]
  refine ⟨6, mem_Icc.2 ⟨by norm_num, le_rfl⟩, ?_⟩
  rw [pairedMixtureLR_dirac_six]
  have he := exp_one_gt_d9
  have h3 : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
  rw [h3]
  have h20 : (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
  calc (1 / 20 : ℝ)⁻¹ = 20 := by norm_num
    _ ≤ 2.7182818283 ^ 3 := h20
    _ ≤ exp 1 ^ 3 := by gcongr

/-! ## Unit standardization -/

/-- With the arm variance `1/2` the standardizing factor `√(2 v)` is `1`: the mixture likelihood
ratio is the mixture, over `H` itself, of the exponential tilts `exp (d S_n - d² n / 2)` of the
plain sum `S_n` of the differences `y_i - x_i`. -/
example (H : Measure ℝ) (n : ℕ) (ω : ℕ → ℝ × ℝ) :
    pairedMixtureLR (1 / 2) H n ω =
      ∫ d, exp (d * ∑ i ∈ range n, ((ω i).2 - (ω i).1) - d ^ 2 * n / 2) ∂H := by
  have h : √(2 * (((1 / 2 : ℝ≥0)) : ℝ)) = 1 := by norm_num
  rw [pairedMixtureLR_eq_integral_map (by norm_num), h]
  simp

/-! ## Type I error for two Gaussian arms with a common mean -/

/-- For two arms with the common mean `3` and variance `1/2`, and a standard normal mixing
distribution, the running p-value is ever at most `α ≥ 0` with probability at most `α`. -/
example {α : ℝ} (hα : 0 ≤ α) :
    (pairedGaussianNullLaw 3 (1 / 2)).real
        {ω | ∃ n, runningPValue (pairedMixtureLR (1 / 2) (gaussianReal 0 1)) n ω ≤ α} ≤ α :=
  measureReal_exists_runningPValue_pairedMixtureLR_le 3 (by norm_num) (gaussianReal 0 1) hα

/-- For the same arms, the running p-value after ten pairs is at most `1/20` with probability at
most `1/20`. -/
example :
    pairedGaussianNullLaw 3 (1 / 2)
        {ω | runningPValue (pairedMixtureLR (1 / 2) (gaussianReal 0 1)) 10 ω ≤ 1 / 20} ≤
      ENNReal.ofReal (1 / 20) :=
  isValidPValue_runningPValue_pairedMixtureLR_at 3 (by norm_num) (gaussianReal 0 1) (fun _ ↦ 10)
    (1 / 20) ⟨by norm_num, by norm_num⟩

/-- For the same arms, the running p-value after three pairs is a measurable function of the
first three pairs. -/
example : Measurable[observationFiltration (ℝ × ℝ) 3]
    (runningPValue (pairedMixtureLR (1 / 2) (gaussianReal 0 1)) 3) :=
  (stronglyAdapted_runningPValue_pairedMixtureLR (by norm_num) (gaussianReal 0 1) 3).measurable

end MathlibExtTest.MixtureSPRT
