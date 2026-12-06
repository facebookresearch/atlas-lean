/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseenConstantEsseenBernoulliAsymptoticLowerBoundHolds

/-!
# Tests for Esseen's asymptotic lower bound for a two-point law

We instantiate `BerryEsseenWanted.esseenBernoulliAsymptoticLowerBound_holds` at the concrete
tolerance `ε = 1/10` and threshold `N = 1000`, and derive two corollaries: no coefficient below
Esseen's constant is an admissible Berry–Esseen coefficient for all standardized two-point laws,
and the Kolmogorov error of the law it provides is positive at arbitrarily large sample sizes.
-/

public section

open MeasureTheory BerryEsseenModel BerryEsseenConstant

namespace MathlibExtTest.Probability.BerryEsseenConstantEsseenBernoulliAsymptoticLowerBoundHolds

/-- The lower bound at the tolerance `ε = 1/10` and the sample-size threshold `N = 1000`. -/
example : ∃ μ : Measure ℝ, IsBernoulliLaw μ ∧ ∃ n : ℕ+, 1000 ≤ n.1 ∧
    (esseenConstant - 1 / 10) * thirdMoment μ / Real.sqrt (n.1 : ℝ) ≤ kolmogorovError μ n := by
  obtain ⟨μ, hμ, h⟩ := BerryEsseenWanted.esseenBernoulliAsymptoticLowerBound_holds
  exact ⟨μ, hμ, h (1 / 10) (by norm_num) 1000⟩

/-- Every Berry–Esseen coefficient that is admissible for all standardized two-point laws is at
least Esseen's constant `(√10 + 3) / (6 √(2π))`. -/
theorem esseenConstant_le_of_isBernoulliAdmissible {C : ℝ} (hC : IsBernoulliAdmissible C) :
    esseenConstant ≤ C := by
  obtain ⟨μ, hμ, h⟩ := BerryEsseenWanted.esseenBernoulliAsymptoticLowerBound_holds
  by_contra hlt
  have hlt' : C < esseenConstant := not_le.mp hlt
  obtain ⟨n, -, hn⟩ := h ((esseenConstant - C) / 2) (by linarith) 0
  have hβ : 0 < thirdMoment μ := thirdMoment_positive hμ.1
  have hs : 0 < Real.sqrt (n.1 : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast n.pos)
  have hle := hn.trans (hC μ hμ n)
  rw [div_le_div_iff_of_pos_right hs] at hle
  have := le_of_mul_le_mul_right hle hβ
  linarith

/-- The two-point law provided by the theorem has a positive Kolmogorov error at arbitrarily large
sample sizes: take `ε = C_E / 2`, which keeps the lower bound positive. -/
theorem exists_kolmogorovError_pos : ∃ μ : Measure ℝ, IsBernoulliLaw μ ∧
    ∀ N : ℕ, ∃ n : ℕ+, N ≤ n.1 ∧ 0 < kolmogorovError μ n := by
  obtain ⟨μ, hμ, h⟩ := BerryEsseenWanted.esseenBernoulliAsymptoticLowerBound_holds
  refine ⟨μ, hμ, fun N => ?_⟩
  have hC : 0 < esseenConstant := esseenConstant_positive
  obtain ⟨n, hN, hn⟩ := h (esseenConstant / 2) (by linarith) N
  have hβ : 0 < thirdMoment μ := thirdMoment_positive hμ.1
  have hs : 0 < Real.sqrt (n.1 : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast n.pos)
  exact ⟨n, hN, lt_of_lt_of_le (div_pos (mul_pos (by linarith) hβ) hs) hn⟩

end MathlibExtTest.Probability.BerryEsseenConstantEsseenBernoulliAsymptoticLowerBoundHolds
