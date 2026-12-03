/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Integrals.AffineReciprocal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Distinguishing the logarithmic and cubic increments -/

public section

open Set MeasureTheory intervalIntegral

example : (∫ t in (1 : ℝ)..2, 1 + 2 * t + 3 / (2 + t)) = 4 + 3 * Real.log 4 - 3 * Real.log 3 := by
  have he := integral_affine_reciprocal 1 2 3 2 1 1 2 one_ne_zero (fun x hx => by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
    linarith [hx.1])
  norm_num at he ⊢
  linarith

example : (∫ t in (1 : ℝ)..2, 1 + 2 * t + 3 * t ^ 2) = 11 := by
  norm_num [integral_quadratic]
