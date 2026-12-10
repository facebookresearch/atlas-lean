/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.BernoulliKLRegretLimsup

/-!
# Logarithmic regret from threshold pull-count bounds: tests

Checks of the upper limit bounds: on a one-armed bandit paying `1 / 2`, where no arm is
suboptimal and the threshold bounds hold vacuously, the upper limit of `R_T / log T` is at most
`0`; on a two-armed bandit with means `p_0 < p_1` in `(0, 1)`, threshold bounds for arm `0` give
the upper limit `(p_1 - p_0) / d(p_0, p_1)`; and the eventual form gives
`R_T ≤ (∑_i Δ_i / d(μ_i, μ*) + 1) log T` for all large horizons.
-/

set_option linter.privateModule false

namespace CSLibExtTest.MachineLearning.Bandit.BernoulliKLRegretLimsup

open MeasureTheory Filter Finset InformationTheory Cslib.MachineLearning.Bandit

/-! ## One arm -/

/-- The one-armed bandit whose arm always pays `1 / 2`. -/
noncomputable def halfBandit : StochasticBandit 1 where
  law _ := Measure.dirac (1 / 2)
  isProbabilityMeasure_law _ := inferInstance

theorem halfBandit_hasFiniteMeans : halfBandit.HasFiniteMeans :=
  fun _ ↦ integrable_dirac (by simp)

theorem halfBandit_mean (i : Fin 1) : halfBandit.mean i = 1 / 2 := by
  simp [StochasticBandit.mean, halfBandit]

theorem halfBandit_maxMean : halfBandit.maxMean = 1 / 2 := by
  rw [← halfBandit_mean 0]
  refine le_antisymm (sup'_le _ _ fun i _ ↦ ?_) (halfBandit.mean_le_maxMean 0)
  rw [Subsingleton.elim i 0]

/-- The point `1 / 2` of the unit interval. -/
noncomputable def half : unitInterval := ⟨1 / 2, Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩⟩

/-- With one arm, no arm is suboptimal, the threshold bounds hold vacuously, and the upper limit
of `R_T / log T` is at most `0`. -/
example (π : Policy 1) :
    limsup (fun T : ℕ ↦ regret halfBandit π T / Real.log T) atTop ≤ 0 := by
  obtain ⟨-, -, h⟩ := limsup_regret_div_log_le halfBandit π halfBandit_hasFiniteMeans
    (fun _ ↦ half) halfBandit_mean (fun _ ↦ Set.mem_Ioo.2 ⟨by norm_num [half], by norm_num [half]⟩)
    half halfBandit_maxMean
    (fun i hi ↦ absurd hi (by rw [halfBandit_mean, halfBandit_maxMean]; exact lt_irrefl _))
  simpa [halfBandit_mean, halfBandit_maxMean] using h

/-! ## Two arms with a unique best arm -/

/-- With two arms whose means `p_0 < p_1` lie in `(0, 1)`, threshold bounds for the worse arm `0`
give the upper limit `(p_1 - p_0) / d(p_0, p_1)`. -/
example (ν : StochasticBandit 2) (π : Policy 2) (hν : ν.HasFiniteMeans)
    (p : Fin 2 → unitInterval) (hp : ∀ i, ν.mean i = p i) (hpI : ∀ i, (p i : ℝ) ∈ Set.Ioo 0 1)
    (h01 : ν.mean 0 < ν.mean 1)
    (hT : ∀ x y : unitInterval, ν.mean 0 < x → (x : ℝ) < y → (y : ℝ) < ν.mean 1 →
      ∃ C : ℝ, ∀ T : ℕ, 0 < T → ∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw ν π T ≤
        C + Real.log T / (binaryRelativeEntropy x y).toReal) :
    limsup (fun T : ℕ ↦ regret ν π T / Real.log T) atTop ≤
      (ν.mean 1 - ν.mean 0) / (binaryRelativeEntropy (p 0) (p 1)).toReal := by
  obtain ⟨-, -, h⟩ := limsup_regret_div_log_le_of_unique_best ν π hν p hp hpI 1
    (fun i hi ↦ by fin_cases i; exacts [h01, absurd rfl hi])
    (fun i hi ↦ by fin_cases i; exacts [hT, absurd rfl hi])
  rwa [show (univ : Finset (Fin 2)).erase 1 = {0} by decide, sum_singleton] at h

/-! ## The eventual form -/

/-- The eventual form with `ε = 1`: for all large horizons, the regret is at most
`(∑_i Δ_i / d(p_i, q) + 1) log T`. -/
example {k : ℕ} [NeZero k] (ν : StochasticBandit k) (π : Policy k) (hν : ν.HasFiniteMeans)
    (p : Fin k → unitInterval) (hp : ∀ i, ν.mean i = p i) (hpI : ∀ i, (p i : ℝ) ∈ Set.Ioo 0 1)
    (q : unitInterval) (hq : ν.maxMean = q)
    (hT : ∀ i, ν.mean i < ν.maxMean → ∀ x y : unitInterval, ν.mean i < x → (x : ℝ) < y →
      (y : ℝ) < ν.maxMean → ∃ C : ℝ, ∀ T : ℕ, 0 < T →
        ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π T ≤
          C + Real.log T / (binaryRelativeEntropy x y).toReal) :
    ∀ᶠ T : ℕ in atTop, regret ν π T ≤
      (∑ i, (ν.maxMean - ν.mean i) / (binaryRelativeEntropy (p i) q).toReal + 1) *
        Real.log T := by
  filter_upwards [eventually_regret_div_log_le_add ν π hν p hp hpI q hq hT one_pos,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0]
    with T hT1 hT2
  exact (div_le_iff₀ hT2).1 hT1

end CSLibExtTest.MachineLearning.Bandit.BernoulliKLRegretLimsup
