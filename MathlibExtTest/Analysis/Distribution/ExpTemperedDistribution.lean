/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Distribution.ExpTemperedDistribution

open MeasureTheory
open scoped SchwartzMap

-- Every tempered distribution differs from integration against `eˣ` on some compactly supported
-- Schwartz function.
example (T : 𝓢'(ℝ, ℂ)) : ∃ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ ∧
    T φ ≠ ∫ x, ((Real.exp x : ℝ) : ℂ) * φ x := by
  by_contra h
  push Not at h
  exact ExpTemperedDistribution.not_exists_temperedDistribution_exp ⟨T, h⟩

-- The faster oscillation of `eˣ cos(eˣ)` makes it tempered although `|eˣ cos(eˣ)|` is not bounded
-- by any polynomial: the two statements hold together.
example : (∃ T : 𝓢'(ℝ, ℂ), ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ →
      T φ = ∫ x, ((Real.exp x * Real.cos (Real.exp x) : ℝ) : ℂ) * φ x) ∧
    ¬ ∃ T : 𝓢'(ℝ, ℂ), ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ →
      T φ = ∫ x, ((Real.exp x : ℝ) : ℂ) * φ x :=
  ⟨ExpTemperedDistribution.exists_temperedDistribution_exp_mul_cos_exp,
    ExpTemperedDistribution.not_exists_temperedDistribution_exp⟩
