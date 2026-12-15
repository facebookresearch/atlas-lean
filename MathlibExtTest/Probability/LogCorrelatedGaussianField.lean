/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LogCorrelatedGaussianField

/-! # Tests for `MathlibExt.Probability.LogCorrelatedGaussianField`

The covariance clause forces the kernel pairing of the witnessing `g` to be nonnegative on the
diagonal, and every value of the field is integrable and centred.
-/

open MeasureTheory TopologicalSpace
open scoped Distributions

namespace MathlibExt.Probability

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- A log-correlated field makes its kernel's pairing nonnegative on the diagonal. -/
example {D : Opens (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} {h : 𝓓(D, ℝ) → Ω → ℝ}
    (hh : IsLogCorrelatedGaussianField D P h) :
    ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ, ∀ f : 𝓓(D, ℝ),
      0 ≤ ∫ x, ∫ y, (Real.log ‖x - y‖⁻¹ + g x y) * f x * f y := by
  obtain ⟨g, -, -, -, -, hcov⟩ := hh
  refine ⟨g, fun f => ?_⟩
  rw [← hcov f f]
  exact integral_nonneg fun ω => mul_self_nonneg (h f ω)

/-- Every value of a log-correlated field is integrable and centred. -/
example {D : Opens (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} {h : 𝓓(D, ℝ) → Ω → ℝ}
    (hh : IsLogCorrelatedGaussianField D P h) (f : 𝓓(D, ℝ)) : Integrable (h f) P ∧
      ∫ ω, h f ω ∂P = 0 :=
  hh.choose_spec.2.2.2.1 f

end MathlibExt.Probability
