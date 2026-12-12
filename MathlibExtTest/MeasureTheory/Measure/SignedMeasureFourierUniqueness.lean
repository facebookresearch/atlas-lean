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

-- Bass's setting: finite signed measures on `ℝ³` with equal Fourier transforms are equal.
example {s t : SignedMeasure (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ u, ∫ᵛ x, Complex.exp (⟪x, u⟫_ℝ * Complex.I) ∂<•s =
      ∫ᵛ x, Complex.exp (⟪x, u⟫_ℝ * Complex.I) ∂<•t) : s = t :=
  SignedMeasureFourierUniqueness.eq_of_integral_exp_eq h

-- If `δ₀ - μ` and `δ₀ - ν` have the same Fourier transform on `ℝ`, then `μ = ν`
-- as signed measures.
example {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ u, charFun (Measure.dirac 0) u - charFun μ u =
      charFun (Measure.dirac 0) u - charFun ν u) :
    μ.toSignedMeasure = ν.toSignedMeasure := by
  have := SignedMeasureFourierUniqueness.toSignedMeasure_sub_eq_of_charFun_sub_eq h
  simpa using this
