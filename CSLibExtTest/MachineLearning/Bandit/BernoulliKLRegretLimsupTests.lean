/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.BernoulliKLRegretLimsup
import CSLibExt.MachineLearning.Bandit.DeterministicPolicy

/-!
# Logarithmic regret from threshold pull-count bounds: tests

Checks of the upper limit bounds: on a one-armed bandit paying `1 / 2`, where no arm is
suboptimal and the threshold bounds hold vacuously, the upper limit of `R_T / log T` is at most
`0`; on a two-armed bandit with means `p_0 < p_1` in `(0, 1)`, threshold bounds for arm `0` give
the upper limit `(p_1 - p_0) / d(p_0, p_1)`; the eventual form gives
`R_T ≤ (∑_i Δ_i / d(μ_i, μ*) + 1) log T` for all large horizons; and, on the two-armed
bandit whose arms always pay `1 / 4` and `1 / 2`, under the deterministic policy that always
pulls the better arm `1`, the threshold bounds are derived with `C = 0` (arm `0` is never
pulled) and all three results apply, with the coefficient `(1 / 4) / d(1 / 4, 1 / 2)`.
-/

set_option linter.privateModule false

namespace CSLibExtTest.MachineLearning.Bandit.BernoulliKLRegretLimsup

open MeasureTheory ProbabilityTheory Filter Finset InformationTheory Cslib.MachineLearning.Bandit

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

/-! ## A concrete two-armed bandit and policy -/

/-- The point `1 / 4` of the unit interval. -/
noncomputable def quarter : unitInterval := ⟨1 / 4, Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩⟩

theorem coe_quarter : (quarter : ℝ) = 1 / 4 := rfl

theorem coe_half : (half : ℝ) = 1 / 2 := rfl

/-- The means `1 / 4` and `1 / 2` of the two arms, as points of the unit interval. -/
noncomputable def prob : Fin 2 → unitInterval := ![quarter, half]

/-- The two-armed bandit whose arm `i` always pays `prob i`: arm `0` pays `1 / 4` and arm `1`
pays `1 / 2`. -/
noncomputable def twoArmBandit : StochasticBandit 2 where
  law i := Measure.dirac (prob i : ℝ)
  isProbabilityMeasure_law _ := inferInstance

theorem twoArmBandit_hasFiniteMeans : twoArmBandit.HasFiniteMeans :=
  fun _ ↦ integrable_dirac (by simp)

theorem twoArmBandit_mean (i : Fin 2) : twoArmBandit.mean i = prob i := by
  simp [StochasticBandit.mean, twoArmBandit]

theorem twoArmBandit_mean_zero : twoArmBandit.mean 0 = 1 / 4 := by
  rw [twoArmBandit_mean]; norm_num [prob, coe_quarter]

theorem twoArmBandit_mean_one : twoArmBandit.mean 1 = 1 / 2 := by
  rw [twoArmBandit_mean]; norm_num [prob, coe_half]

theorem twoArmBandit_maxMean : twoArmBandit.maxMean = 1 / 2 := by
  rw [← twoArmBandit_mean_one]
  refine le_antisymm (sup'_le _ _ ?_) (twoArmBandit.mean_le_maxMean 1)
  refine Fin.forall_fin_two.2 ⟨fun _ ↦ ?_, fun _ ↦ le_rfl⟩
  rw [twoArmBandit_mean_zero, twoArmBandit_mean_one]; norm_num

theorem prob_mem_Ioo : ∀ i, (prob i : ℝ) ∈ Set.Ioo 0 1 :=
  Fin.forall_fin_two.2
    ⟨Set.mem_Ioo.2 ⟨by norm_num [prob, coe_quarter], by norm_num [prob, coe_quarter]⟩,
      Set.mem_Ioo.2 ⟨by norm_num [prob, coe_half], by norm_num [prob, coe_half]⟩⟩

/-- The choice of arm `1`, the arm of larger mean, after every history. -/
def alwaysOne (t : ℕ) (_ : History 2 t) : Fin 2 := 1

theorem measurable_alwaysOne (t : ℕ) : Measurable (alwaysOne t) := measurable_const

/-- The deterministic policy that always pulls arm `1`. -/
noncomputable def alwaysOnePolicy : Policy 2 where
  kernel t := Kernel.deterministic (alwaysOne t) (measurable_alwaysOne t)
  isMarkovKernel_kernel t := Kernel.isMarkovKernel_deterministic (measurable_alwaysOne t)

/-- Its run never pulls arm `0`. -/
theorem pullCount_detRun_alwaysOne (x : ℕ → Fin 2 → ℝ) :
    ∀ n, pullCount 0 (detRun alwaysOne x n) = 0
  | 0 => by simp [pullCount]
  | n + 1 => by
    rw [detRun_succ, pullCount_snoc, pullCount_detRun_alwaysOne x n]
    simp [alwaysOne]

/-- So the expected pull count of arm `0` is `0` at every horizon. -/
theorem integral_pullCount_zero_alwaysOne (n : ℕ) :
    ∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw twoArmBandit alwaysOnePolicy n = 0 := by
  rw [integral_canonicalLaw_eq_integral_detRun twoArmBandit alwaysOnePolicy measurable_alwaysOne
    (fun _ ↦ rfl) n (g := fun h ↦ (pullCount 0 h : ℝ))
    ((measurable_of_countable Nat.cast).comp (measurable_pullCount 0))]
  simp [pullCount_detRun_alwaysOne]

/-- The threshold bounds, derived with `C = 0`: arm `0` is the only suboptimal arm, and its
expected pull count `0` is at most `0 + log T / d(x, y)` for all thresholds and horizons. -/
theorem threshold_bounds_alwaysOne : ∀ i, twoArmBandit.mean i < twoArmBandit.maxMean →
    ∀ x y : unitInterval, twoArmBandit.mean i < x → (x : ℝ) < y →
      (y : ℝ) < twoArmBandit.maxMean → ∃ C : ℝ, ∀ T : ℕ, 0 < T →
        ∫ h, (pullCount i h : ℝ) ∂canonicalLaw twoArmBandit alwaysOnePolicy T ≤
          C + Real.log T / (binaryRelativeEntropy x y).toReal := by
  refine Fin.forall_fin_two.2 ⟨fun _ x y _ _ _ ↦ ⟨0, fun T _ ↦ ?_⟩, fun hi ↦ ?_⟩
  · rw [integral_pullCount_zero_alwaysOne, zero_add]
    exact div_nonneg (Real.log_natCast_nonneg T)
      (EReal.toReal_nonneg (binaryRelativeEntropy_spec x y).2.2.2.2.2.2.2.2.2)
  · exact absurd hi (by rw [twoArmBandit_maxMean, twoArmBandit_mean_one]; exact lt_irrefl _)

/-- The coefficient of the bound: the term of the best arm `1` is `0`, and the sum over the arms is
`(1 / 4) / d(1 / 4, 1 / 2)`. -/
theorem sum_twoArmBandit :
    ∑ i, (twoArmBandit.maxMean - twoArmBandit.mean i) /
        (binaryRelativeEntropy (prob i) half).toReal =
      (1 / 4) / (binaryRelativeEntropy quarter half).toReal := by
  rw [Fin.sum_univ_two, twoArmBandit_maxMean, twoArmBandit_mean_zero, twoArmBandit_mean_one]
  norm_num [prob]

/-- The eventual form on this instance, with `ε = 1 / 10`: for all large horizons,
`R_T / log T ≤ (1 / 4) / d(1 / 4, 1 / 2) + 1 / 10`. -/
example : ∀ᶠ T : ℕ in atTop, regret twoArmBandit alwaysOnePolicy T / Real.log T ≤
    (1 / 4) / (binaryRelativeEntropy quarter half).toReal + 1 / 10 := by
  have h := eventually_regret_div_log_le_add twoArmBandit alwaysOnePolicy
    twoArmBandit_hasFiniteMeans prob twoArmBandit_mean prob_mem_Ioo half twoArmBandit_maxMean
    threshold_bounds_alwaysOne (ε := 1 / 10) (by norm_num)
  rwa [sum_twoArmBandit] at h

/-- The upper limit form on this instance: `R_T / log T` is bounded above and below, and its upper
limit in `ℝ` is at most `(1 / 4) / d(1 / 4, 1 / 2)`. -/
example : IsBoundedUnder (· ≤ ·) atTop
      (fun T : ℕ ↦ regret twoArmBandit alwaysOnePolicy T / Real.log T) ∧
    IsBoundedUnder (· ≥ ·) atTop
      (fun T : ℕ ↦ regret twoArmBandit alwaysOnePolicy T / Real.log T) ∧
    limsup (fun T : ℕ ↦ regret twoArmBandit alwaysOnePolicy T / Real.log T) atTop ≤
      (1 / 4) / (binaryRelativeEntropy quarter half).toReal := by
  have h := limsup_regret_div_log_le twoArmBandit alwaysOnePolicy twoArmBandit_hasFiniteMeans
    prob twoArmBandit_mean prob_mem_Ioo half twoArmBandit_maxMean threshold_bounds_alwaysOne
  rwa [sum_twoArmBandit] at h

/-- The unique-best-arm form on this instance, with the best arm `1`: the sum runs over arm `0`
alone, and `R_T / log T` is bounded with upper limit at most `(1 / 4) / d(1 / 4, 1 / 2)`. -/
example : IsBoundedUnder (· ≤ ·) atTop
      (fun T : ℕ ↦ regret twoArmBandit alwaysOnePolicy T / Real.log T) ∧
    IsBoundedUnder (· ≥ ·) atTop
      (fun T : ℕ ↦ regret twoArmBandit alwaysOnePolicy T / Real.log T) ∧
    limsup (fun T : ℕ ↦ regret twoArmBandit alwaysOnePolicy T / Real.log T) atTop ≤
      (1 / 4) / (binaryRelativeEntropy quarter half).toReal := by
  have h := limsup_regret_div_log_le_of_unique_best twoArmBandit alwaysOnePolicy
    twoArmBandit_hasFiniteMeans prob twoArmBandit_mean prob_mem_Ioo 1
    (Fin.forall_fin_two.2
      ⟨fun _ ↦ by rw [twoArmBandit_mean_zero, twoArmBandit_mean_one]; norm_num,
        fun hi ↦ absurd rfl hi⟩)
    (Fin.forall_fin_two.2
      ⟨fun _ x y hx hxy hy ↦ threshold_bounds_alwaysOne 0
        (by rw [twoArmBandit_mean_zero, twoArmBandit_maxMean]; norm_num) x y hx hxy
        (by rw [twoArmBandit_maxMean, ← twoArmBandit_mean_one]; exact hy),
      fun hi ↦ absurd rfl hi⟩)
  rw [show (univ : Finset (Fin 2)).erase 1 = {0} by decide, sum_singleton,
    twoArmBandit_mean_zero, twoArmBandit_mean_one] at h
  refine ⟨h.1, h.2.1, h.2.2.trans_eq ?_⟩
  norm_num [prob]

end CSLibExtTest.MachineLearning.Bandit.BernoulliKLRegretLimsup
