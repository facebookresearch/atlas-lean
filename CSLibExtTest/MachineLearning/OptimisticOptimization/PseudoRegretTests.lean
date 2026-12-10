/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.PseudoRegret
import CSLibExtTest.MachineLearning.OptimisticOptimization.NoisyEvaluationsTests

/-!
# Cumulative pseudo-regret tests

Checks on concrete instances:
- two arms on `Bool` with deterministic rewards, `false` paying `0` and `true` paying `1`, where
  the history that evaluates `false`, `true`, `false` has pseudo-regret `3 · 1 - (0 + 1 + 0) = 2`,
  whatever its rewards;
- the rewards `x ↦ x` on `[0, 1]` (`identityRewards`), where two rounds at the points `0` and `1`
  give `2 · 1 - (0 + 1) = 1`, and two rounds at the best point `1` give `0`, the equality case of
  `pseudoRegret_nonneg`;
- the boundary `n = 0`, where the pseudo-regret is `0`;
- the measurability of the pseudo-regret.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization

open MeasureTheory ProbabilityTheory unitInterval Cslib.MachineLearning.OptimisticOptimization

/-! ## Two arms with deterministic rewards -/

/-- Two arms on `Bool`: an evaluation at `false` returns `0`, and one at `true` returns `1`. -/
noncomputable def twoArmRewards : NoisyEvaluations Bool where
  kernel := Kernel.deterministic (fun b ↦ if b then (1 : I) else 0) (measurable_of_countable _)
  isMarkovKernel_kernel := inferInstance

theorem meanPayoff_twoArmRewards (b : Bool) :
    meanPayoff twoArmRewards b = if b then 1 else 0 := by
  cases b <;> simp [meanPayoff, twoArmRewards, Kernel.deterministic_apply]

theorem bestMeanPayoff_twoArmRewards : bestMeanPayoff twoArmRewards = 1 := by
  refine le_antisymm (bestMeanPayoff_mem_Icc twoArmRewards).2 ?_
  simpa [meanPayoff_twoArmRewards] using meanPayoff_le_bestMeanPayoff twoArmRewards true

/-- Evaluating `false`, `true`, `false` gives `R_3 = 3 · 1 - (0 + 1 + 0) = 2`, whatever the
rewards. -/
example (y : Fin 3 → I) :
    pseudoRegret twoArmRewards 3 (fun t ↦ (![false, true, false] t, y t)) = 2 := by
  rw [pseudoRegret, Fin.sum_univ_three]
  simp [bestMeanPayoff_twoArmRewards, meanPayoff_twoArmRewards]
  norm_num

/-! ## The rewards `x ↦ x` on `[0, 1]` -/

theorem bestMeanPayoff_identityRewards : bestMeanPayoff identityRewards = 1 := by
  refine le_antisymm (bestMeanPayoff_mem_Icc identityRewards).2 ?_
  simpa [meanPayoff_identityRewards] using meanPayoff_le_bestMeanPayoff identityRewards 1

/-- Two rounds at the points `0` and `1` give `R_2 = 2 · 1 - (0 + 1) = 1`. -/
example (y₁ y₂ : I) : pseudoRegret identityRewards 2 ![(0, y₁), (1, y₂)] = 1 := by
  simp [pseudoRegret, bestMeanPayoff_identityRewards, meanPayoff_identityRewards,
    Fin.sum_univ_two]
  norm_num

/-- Two rounds at the best point `1` give `R_2 = 0`: the bound `pseudoRegret_nonneg` is attained. -/
example (y₁ y₂ : I) : pseudoRegret identityRewards 2 ![(1, y₁), (1, y₂)] = 0 := by
  simp [pseudoRegret, bestMeanPayoff_identityRewards, meanPayoff_identityRewards,
    Fin.sum_univ_two]
  norm_num

example {n : ℕ} (h : History I n) : 0 ≤ pseudoRegret identityRewards n h :=
  pseudoRegret_nonneg identityRewards h

/-! ## The boundary `n = 0` and measurability -/

/-- After `0` rounds the pseudo-regret is `0`. -/
example {X : Type*} [MeasurableSpace X] [Nonempty X] (ν : NoisyEvaluations X) (h : History X 0) :
    pseudoRegret ν 0 h = 0 := by
  simp [pseudoRegret]

example : Measurable (pseudoRegret twoArmRewards 3) :=
  measurable_pseudoRegret twoArmRewards 3

end CSLibExtTest.MachineLearning.OptimisticOptimization
