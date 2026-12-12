/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.SequentialHalving.Analysis
import Mathlib.Probability.Distributions.Bernoulli

/-! # Concrete rounding and reward-law tests for sequential halving -/

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
open Cslib.MachineLearning.Bandit.SequentialHalving

public section

namespace CSLibExtTest.MachineLearning.Bandit.SequentialHalving

/-- Three arms and a budget of 4096 give two phases: 682 fresh observations per survivor, then
1024, for 4094 pulls in total. -/
theorem three_arm_rounded_allocations : numPhases 3 = 2 ∧ phaseLength 3 4096 0 = 682 ∧
    phaseLength 3 4096 1 = 1024 ∧ budgetUsed 3 4096 = 4094 := by decide

private noncomputable def probs : Fin 2 → unitInterval := ![⟨3/4, by norm_num⟩, ⟨1/4, by norm_num⟩]

private noncomputable def coinBandit {k : ℕ} (p : Fin k → unitInterval) : StochasticBandit k where
  law i := bernoulliMeasure (1 : ℝ) 0 (p i)
  isProbabilityMeasure_law _ := inferInstance

private noncomputable abbrev coins := coinBandit probs

private theorem support {k : ℕ} (p : Fin k → unitInterval) (i : Fin k) :
    ∀ᵐ y ∂(coinBandit p).law i, y ∈ Set.Icc 0 1 := by
  change ∀ᵐ y ∂bernoulliMeasure (1 : ℝ) 0 (p i), y ∈ Set.Icc 0 1
  rw [ae_iff]
  change bernoulliMeasure (1 : ℝ) 0 (p i) (Set.Icc (0 : ℝ) 1)ᶜ = 0
  rw [bernoulliMeasure_apply _ measurableSet_Icc.compl]
  norm_num

private theorem mean_coins {k : ℕ} (p : Fin k → unitInterval) (i : Fin k) :
    (coinBandit p).mean i = (p i : ℝ) := by
  change (∫ y, y ∂bernoulliMeasure (1 : ℝ) 0 (p i)) = _
  rw [integral_bernoulliMeasure]
  simp

private theorem best_coins : ∀ i ≠ (0 : Fin 2), coins.mean i < coins.mean 0 := by
  intro i hi
  fin_cases i <;> norm_num [coins, mean_coins, probs] at *

private theorem complexity_coins : SuccessiveRejects.gapComplexity coins (Equiv.refl _) = 8 := by
  let f := fun i : Fin 2 ↦ (i.val + 1 : ℝ) / (coins.mean 0 - coins.mean i)^2
  change univ.sup' univ_nonempty f = 8
  apply le_antisymm
  · apply sup'_le
    intro i _
    fin_cases i <;> norm_num [f, coins, mean_coins, probs]
  · have e : f 1 = 8 := by norm_num [f, coins, mean_coins, probs]
    rw [← e]; exact le_sup' f (mem_univ (1 : Fin 2))

-- Eight fresh observations per arm, starting at offset seven, on Bernoulli(3/4) and Bernoulli(1/4).
example : (Cslib.MachineLearning.UCB.stackLaw coins).real {X |
    Cslib.MachineLearning.UCB.empMean (fun u ↦ X (7 + u) 0) 8 ≤
      Cslib.MachineLearning.UCB.empMean (fun u ↦ X (7 + u) 1) 8} ≤ Real.exp (-2) := by
  have h := Cslib.MachineLearning.Bandit.SequentialHalving.measureReal_batchComparison_le
    (support probs) (a := 0) (i := 1) (by decide)
    (by norm_num [coins, mean_coins, probs]) 7 8 (by decide)
  norm_num [coins, mean_coins, probs] at h ⊢
  exact h

-- The same risk bound also holds for the stack implementation of the full phase algorithm.
example : (Cslib.MachineLearning.UCB.stackLaw coins).real {X | stackRecommendation 256 X ≠ 0} ≤
    3 * Real.exp (-4) := by
  have H := measureReal_stackRecommendation_ne_le (by decide : 2 ≤ 2) (support probs) 256
    (Equiv.refl (Fin 2)) best_coins
  norm_num [complexity_coins, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at H ⊢
  exact H

-- Three stochastic variants, with the best in the middle rather than at physical index zero.
private noncomputable def threeProbs : Fin 3 → unitInterval :=
  ![⟨1/2, by norm_num⟩, ⟨3/4, by norm_num⟩, ⟨1/4, by norm_num⟩]

private noncomputable abbrev threeCoins := coinBandit threeProbs
private def rankThree : Equiv.Perm (Fin 3) := Equiv.swap 0 1

private theorem best_three :
    ∀ i ≠ rankThree 0, threeCoins.mean i < threeCoins.mean (rankThree 0) := by
  intro i hi
  fin_cases i <;> norm_num [rankThree, Equiv.swap_apply_def, mean_coins, threeProbs] at *

private theorem complexity_three : SuccessiveRejects.gapComplexity threeCoins rankThree = 32 := by
  let f := fun i : Fin 3 ↦ (i.val + 1 : ℝ) /
    (threeCoins.mean (rankThree 0) - threeCoins.mean (rankThree i)) ^ 2
  change univ.sup' univ_nonempty f = 32
  apply le_antisymm
  · apply sup'_le
    intro i _
    fin_cases i <;> norm_num [f, rankThree, Equiv.swap_apply_def, mean_coins, threeProbs]
  · have he : f 1 = 32 := by
      norm_num [f, rankThree, Equiv.swap_apply_def, mean_coins, threeProbs]
    rw [← he]; exact le_sup' f (mem_univ (1 : Fin 3))

private theorem numeric_three : 3 * Real.logb 2 3 *
    Real.exp (-((4096 : ℝ) / (8 * 32 * Real.logb 2 3))) ≤ 6 * Real.exp (-8) := by
  have hpos : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
  have hL : Real.logb 2 3 ≤ 2 := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 2 ^ (2 : ℕ))
    simpa only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      Nat.cast_ofNat, mul_one] using h
  have he : 8 ≤ (4096 : ℝ) / (8 * 32 * Real.logb 2 3) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (neg_le_neg he)) (Real.exp_pos _).le
    (by norm_num)

example : (Cslib.MachineLearning.UCB.stackLaw threeCoins).real
    {X | stackRecommendation 4096 X ≠ 1} ≤ 6 * Real.exp (-8) := by
  have h := measureReal_stackRecommendation_ne_le (by decide : 2 ≤ 3) (support threeProbs) 4096
    rankThree best_three
  rw [complexity_three] at h
  simpa only [rankThree, Equiv.swap_apply_left, Nat.cast_ofNat] using h.trans numeric_three

example : 6 * Real.exp (-8) < 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (8 : ℝ)]
-- Under two nondegenerate Bernoulli laws, the canonical guarantee gives a bound below one.
example : (canonicalLaw coins (policy 256) 256).real {h | histRecommendation 256 h ≠ 0} ≤
    3 * Real.exp (-4) := by
  have H := measureReal_histRecommendation_ne_le (by decide : 2 ≤ 2) (support probs) 256
    (Equiv.refl (Fin 2)) best_coins
  norm_num [complexity_coins, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at H ⊢
  exact H

example : 3 * Real.exp (-4) < 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (4 : ℝ)]

-- Non-dyadic A/B/n: three distinct success probabilities, and arm one is uniquely best.
example : (canonicalLaw threeCoins (policy 4096) 4096).real
    {h | histRecommendation 4096 h ≠ 1} ≤ 6 * Real.exp (-8) := by
  have h := measureReal_histRecommendation_ne_le (by decide : 2 ≤ 3) (support threeProbs) 4096
    rankThree best_three
  rw [complexity_three] at h
  simpa only [rankThree, Equiv.swap_apply_left, Nat.cast_ofNat] using h.trans numeric_three

end CSLibExtTest.MachineLearning.Bandit.SequentialHalving
