/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.GaussianCommitComparison.Regret

/-! # Concrete tests of the two-arm horizon-index policy and its extended regret bound -/

public section

open Cslib.MachineLearning.Bandit Cslib.MachineLearning.Bandit.GaussianCommitComparison

namespace CSLibExtTest.MachineLearning.Bandit.GaussianCommitComparison

-- Equal infinite indices on the empty history use the lower-index tie rule.
example (T : ℕ) : ucbStarArm T (default : History 2 0) = 0 := by
  simp [ucbStarArm, horizonIndex, pullCount]

-- A previously unseen arm is selected even if the first reward is arbitrarily high.
example (T : ℕ) (r : ℝ) : ucbStarArm T (fun _ : Fin 1 ↦ ((0 : Fin 2), r)) = 1 := by
  let h : History 2 1 := fun _ ↦ (0, r)
  have h₀ : pullCount 0 h = 1 := by simp [h, pullCount]
  have h₁ : pullCount 1 h = 0 := by simp [h, pullCount]
  change ucbStarArm T h = 1
  have ht : horizonIndex T h 1 = ⊤ := by simp only [horizonIndex, h₁, ↓reduceIte]
  have hf : horizonIndex T h 0 < ⊤ := by
    simp only [horizonIndex, h₀, Nat.one_ne_zero, ↓reduceIte]
    exact EReal.coe_lt_top _
  simp [ucbStarArm, ht, hf.not_ge]

-- A concrete bandit has arm means zero and one and independent unit-variance Gaussian rewards.
private noncomputable def unitGap : StochasticBandit 2 where
  law j := ProbabilityTheory.gaussianReal (![0, 1] j) 1
  isProbabilityMeasure_law _ := inferInstance

/-- The extended-real upper bound for the concrete Gaussian bandit with unit gap. -/
private theorem unitGap_limsup : Filter.limsup
    (fun T : ℕ ↦ ENNReal.ofReal (regret unitGap (ucbStar T) T / Real.log T)) Filter.atTop ≤ 2 := by
  simpa using limsup_regret_ucbStar_div_log ![0, 1] (by norm_num) unitGap (fun _ ↦ rfl)

open Finset MeasureTheory ProbabilityTheory Real

-- A concrete measurable event in a nonempty history, regardless of its probability.
example : MeasurableSet {h : History 2 3 | ucbStarArm 8 h = 1} :=
  measurable_ucbStarArm 8 3 (measurableSet_singleton (1 : Fin 2))

/-- Throughout a two-pull experiment the positive-count horizon bonus is at most two. -/
theorem bonus_two (s : ℕ) (hs : s ∈ Icc 1 2) : horizonBonus 2 s ≤ 2 := by
  obtain ⟨hl, hu⟩ := mem_Icc.mp hs
  interval_cases s
  · simp only [horizonBonus, Nat.cast_one, Nat.cast_ofNat, div_one]
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  · norm_num [horizonBonus]

private noncomputable def highLow (_ : ℕ) (j : Fin 2) : ℝ := if j = 0 then 3 else -1

-- A two-round path with genuinely separated scores satisfies both good-event hypotheses.
example : pullCount 1 (starRun 2 highLow 2) ≤ 1 := by
  have av (s : ℕ) (hs : s ∈ Icc 1 2) (j : Fin 2) :
      Cslib.MachineLearning.UCB.empMean (fun u ↦ highLow u j) s = if j = 0 then 3 else -1 := by
    obtain ⟨hl, hu⟩ := mem_Icc.mp hs
    interval_cases s <;> fin_cases j <;>
      norm_num [Cslib.MachineLearning.UCB.empMean, highLow, sum_range_succ]
  have hbest (s : ℕ) (hs : s ∈ Icc 1 2) : (2 : ℝ) <
      Cslib.MachineLearning.UCB.empMean (fun u ↦ highLow u 0) s + horizonBonus 2 s := by
    have hb : 0 ≤ horizonBonus 2 s := Real.sqrt_nonneg _
    rw [av s hs]; norm_num; linarith
  have h := pullCount_starRun_le_of_good 2 highLow 0 1 (m := 1) (by decide) 2 0 hbest
    (fun s hs ↦ by simpa using bonus_two s hs)
  have empty : ((Icc 1 2 : Finset ℕ).filter fun s ↦
      (0 : ℝ) ≤ Cslib.MachineLearning.UCB.empMean (fun u ↦ highLow u 1) s) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro s hs
    rw [av s hs]; norm_num
  simpa only [empty, card_empty, add_zero] using h

-- Exercise the canonical integral comparison at positive counts on an actual Gaussian bandit.
example : ∫ h, (pullCount 1 h : ℝ) ∂canonicalLaw unitGap (ucbStar 2) 2 ≤
    1 + ∑ s ∈ Icc 1 2, ((Cslib.MachineLearning.UCB.stackLaw unitGap).real
        {X | 0 ≤ Cslib.MachineLearning.UCB.empMean (fun r ↦ X r 1) s} +
      2 * (Cslib.MachineLearning.UCB.stackLaw unitGap).real
        {X | Cslib.MachineLearning.UCB.empMean (fun r ↦ X r 0) s + horizonBonus 2 s ≤ 2}) := by
  have h := integral_pullCount_star_le (ν := unitGap) 2 0 1 (u := 1) (by decide) 2 0
    (fun s hs ↦ by simpa only [sub_zero, horizonBonus, Nat.cast_ofNat] using bonus_two s hs)
  simpa only [Nat.cast_one, Nat.cast_ofNat, horizonBonus] using h

-- With means zero and one, the regret is exactly the expected number of inferior-arm pulls.
example : regret unitGap (ucbStar 4) 4 = ∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw unitGap
    (ucbStar 4) 4 := by
  have hm (j : Fin 2) : unitGap.mean j = ![(0:ℝ), 1] j := integral_id_gaussianReal
  have hf : unitGap.HasFiniteMeans := fun j ↦
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 (by simp))
  have h := regret_two_eq unitGap (ucbStar 4) 4 1 0 (by norm_num [hm]) hf
  simpa [hm] using h

end CSLibExtTest.MachineLearning.Bandit.GaussianCommitComparison
