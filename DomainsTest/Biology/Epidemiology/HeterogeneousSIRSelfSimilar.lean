/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.HeterogeneousSIRSelfSimilar

/-!
# Tests of Gaussian self-similar reduction

Use nonzero heterogeneity and time-varying coefficients in the existence test, and specialize
separately to the classical SIR conclusion when there is no trait heterogeneity.
-/

namespace DomainsTest.Biology.Epidemiology.HeterogeneousSIRSelfSimilar

open WantedExt.Biology.HeterogeneousSIRSelfSimilarWanted
open MeasureTheory Set

example : ∃ S lam I R : ℝ → ℝ,
    S 0 = 1 ∧ lam 0 = 1 ∧ I 0 = 1 ∧ R 0 = 0 ∧ (∀ t ≥ 0, 0 < lam t) ∧
      IsHeterogeneousSolution 1 1 1 2 (fun t => -t) (fun t => t) (selfSimilarDensity S lam) I R ∧
      HasDerivAt (meanTransmission 1 1 lam) (-1) 0 := by
  obtain ⟨S, lam, I, R, hS, hl, hI, hR, hp, _, hPDE, hb, _⟩ :=
    gaussian_self_similar_reduction (β₀ := 1) (β₁ := 1) (γ := 1) (N := 2)
      (μ₀ := fun t => -t) (D := fun t => t) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ ht => ht) continuous_neg.continuousOn continuous_id.continuousOn 1 1 1 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨S, lam, I, R, hS, hl, hI, hR, hp, hPDE, ?_⟩
  simpa [meanTransmission, hl, hI] using hb 0 le_rfl

example : ∃ S lam I R : ℝ → ℝ,
    lam 0 = 2 ∧ IsHeterogeneousSolution 1 0 1 2 (fun _ => 0) (fun _ => 1)
      (selfSimilarDensity S lam) I R ∧ MathlibExt.Biology.Epidemiology.SIR.IsSolution 1 1 2 S I R := by
  obtain ⟨S, lam, I, R, _, hl, _, _, _, _, hPDE, _, hSIR⟩ :=
    gaussian_self_similar_reduction (β₀ := 1) (β₁ := 0) (γ := 1) (N := 2)
      (μ₀ := fun _ => 0) (D := fun _ => 1) (by norm_num) (by norm_num) (by norm_num) le_rfl
      (fun _ _ => zero_le_one) continuousOn_const continuousOn_const 1 2 1 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨S, lam, I, R, hl, hPDE, hSIR (Or.inl rfl)⟩

end DomainsTest.Biology.Epidemiology.HeterogeneousSIRSelfSimilar
