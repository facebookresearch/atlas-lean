/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ConvexSubGaussianComparisonDavisPowerSharpLower

/-!
# Tests for the Davis–Power lower bound

The lower bound passes to the infimum of admissible variance factors and excludes any
positive real variance factor strictly below the square of the Davis–Power constant.

Source: Davis–Power (2026), Theorem 1, sharpness for every admissible variance factor.
-/

open MathlibExt.Probability.ConvexSubGaussianComparison
open MathlibExt.Probability.ConvexSubGaussianComparisonWanted
open MathlibExt.Probability.ConvexSubGaussianComparisonWantedDavis

namespace MathlibExtTest.Probability.ConvexSubGaussianComparisonDavisPowerSharpLower

example : ENNReal.ofReal (davisPowerC0 ^ 2) ≤ comparisonConstant := by
  exact (le_comparisonConstant_iff _).mpr davisPowerSharpLower

example (v : ℝ) (hv : 0 < v) (hbelow : v < davisPowerC0 ^ 2) :
    ¬IsAdmissibleConstant (ENNReal.ofReal v) := by
  intro h
  have hlower := davisPowerSharpLower (ENNReal.ofReal v) h
  have hstrict : ENNReal.ofReal v < ENNReal.ofReal (davisPowerC0 ^ 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_trans hv hbelow)).mpr hbelow
  exact (not_lt_of_ge hlower) hstrict

-- One witness rules out both smaller Gaussian scales and has no mass at zero.
open MeasureTheory ProbabilityTheory in
example {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h₁ : c₁ < davisPowerC0) (h₂ : c₂ < davisPowerC0) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (μ : @Measure Ω m) (X : Ω → ℝ),
      μ {ω | |X ω| > 0} = 1 ∧
      ¬ConvexDominated μ X (gaussianReal 0 1) (fun g : ℝ => c₁ * g) ∧
      ¬ConvexDominated μ X (gaussianReal 0 1) (fun g : ℝ => c₂ * g) := by
  obtain ⟨Ω, m, μ, _, X, _, htail, hsharp⟩ := davisPowerExtremalAttainment
  refine ⟨Ω, m, μ, X, ?_, hsharp c₁ hc₁ h₁, hsharp c₂ hc₂ h₂⟩
  have hzero := htail 0 le_rfl
  norm_num [gaussianTailEnvelope] at hzero
  exact hzero

end MathlibExtTest.Probability.ConvexSubGaussianComparisonDavisPowerSharpLower
