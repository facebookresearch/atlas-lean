/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.PoincareDiscNeuralField

/-! The zero-frequency horocyclic mode responds only to the mass of the kernel. -/

open Complex MeasureTheory PoincareDiscNeuralField

example (μ : ℝ) (χ : ℝ → ℂ) (τ : ℝ) :
    -1 + (μ : ℂ) * (∫ s : ℝ, χ s * exp (I * (0 : ℂ) * (τ - s))) =
      -1 + (μ : ℂ) * ∫ s : ℝ, χ s := by
  simpa only [ofReal_zero, mul_zero, zero_mul, exp_zero, mul_one, neg_zero] using
    horocyclic_linearized_mode μ 0 χ τ
