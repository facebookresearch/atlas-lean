/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Basic

/-!
# A partially atomic real law is not Gaussian

A real Gaussian law is either a single point mass or has no atoms. In particular, mixing
an absorbing state with a nondegenerate Gaussian fluctuation does not give a Gaussian law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- A real measure assigning a singleton strictly between zero and unit mass is not Gaussian.
The zero-variance case is included: a point mass assigns every singleton either zero or one.
Sources: derived from the real Gaussian law (`IsGaussian.eq_gaussianReal`), using its Dirac
and atomless cases. -/
theorem not_isGaussian_of_partial_atom {μ : Measure ℝ} {x : ℝ}
    (hpos : 0 < μ {x}) (hlt : μ {x} < 1) : ¬ IsGaussian μ := by
  intro hμ
  obtain ⟨m, v, heq⟩ : ∃ (m : ℝ) (v : ℝ≥0), μ = gaussianReal m v :=
    ⟨_, _, IsGaussian.eq_gaussianReal μ hμ⟩
  subst μ
  by_cases hv : v = 0
  · subst v
    by_cases hm : m = x
    · subst m
      simpa [gaussianReal_zero_var] using hlt
    · simpa [gaussianReal_zero_var, Measure.dirac_apply', hm] using hpos
  · letI := nullSingletonClass_gaussianReal (μ := m) hv
    simpa using hpos

end ProbabilityTheory
