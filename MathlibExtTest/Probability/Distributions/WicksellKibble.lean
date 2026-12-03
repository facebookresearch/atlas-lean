/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.WicksellKibble
import Mathlib.Tactic.NormNum

/-! # Controls for the Wicksell–Kibble ratio density -/

open Set ProbabilityTheory ProbabilityTheory.WicksellKibble

-- Shape one need not give a uniform density: unequal rates tilt the independent law.
example : ratioPDFReal 1 2 0 (1 / 4) = 32 / 25 := by
  rw [ratioPDFReal_zero_corr 1 (by norm_num) ⟨by norm_num, by norm_num⟩]
  norm_num [betaPDFReal, beta, Real.Gamma_one, Real.Gamma_nat_eq_factorial]

-- Equal rates alone do not give a beta law: with positive correlation the midpoint rises.
example : ratioPDFReal 1 1 (3 / 4) (1 / 2) = 2 := by
  have hroot : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    norm_num [hroot]
  norm_num [ratioPDFReal, beta, Real.Gamma_one, Real.Gamma_nat_eq_factorial] at h ⊢

-- Endpoint values are zero even at a shape for which the density diverges on approach.
example (θ ρ : ℝ) : ratioPDFReal (1 / 2) θ ρ 0 = 0 ∧ ratioPDFReal (1 / 2) θ ρ 1 = 0 := by
  simp [ratioPDFReal]

-- The joint support excludes both axes: no value of the Bessel series at zero is needed.
example (α p q ρ x : ℝ) : jointPDF α p q ρ (x, 0) = 0 ∧ jointPDF α p q ρ (0, x) = 0 := by
  simp [jointPDF]
