/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Measure.SignedMeasureFourierUniqueness
import Mathlib.Analysis.InnerProductSpace.PiL2

open MeasureTheory
open scoped InnerProductSpace

-- Doubling a finite measure doubles its characteristic function.
example {μ : Measure ℝ} [IsFiniteMeasure μ] (u : ℝ) : charFun (μ + μ) u = 2 * charFun μ u := by
  rw [SignedMeasureFourierUniqueness.charFun_add, two_mul]

-- Euclidean Borel specialization.
example {s t : SignedMeasure (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ u, ∫ᵛ x, Complex.exp (⟪x, u⟫_ℝ * Complex.I) ∂<•s =
      ∫ᵛ x, Complex.exp (⟪x, u⟫_ℝ * Complex.I) ∂<•t) : s = t :=
  SignedMeasureFourierUniqueness.eq_of_integral_exp_eq h

-- For finite measures `μ` and `ν` on `ℝ`, if subtracting their characteristic functions from
-- that of `δ₀` gives equal functions, the associated signed measures agree.
example {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ u, charFun (Measure.dirac 0) u - charFun μ u =
      charFun (Measure.dirac 0) u - charFun ν u) :
    μ.toSignedMeasure = ν.toSignedMeasure := by
  have := SignedMeasureFourierUniqueness.toSignedMeasure_sub_eq_of_charFun_sub_eq h
  simpa using this
