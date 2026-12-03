/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.BranchingProcess.FellerGenealogy

/-!
# Tests for Feller genealogies

Check family relationships as well as cut widths. Distinguish a critical reconstructed
intensity before the cutoff from the birth rate of the unpruned process at that cutoff.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
open MathlibExt.Probability MathlibExt.Probability.FellerGenealogy
open CutForest

namespace MathlibExtTest.Probability.FellerGenealogy

-- These histories agree in both cut widths but not even in their unordered family sizes:
-- one has a family of three and a singleton, the other two pairs.
private def threeAndOne : CutForest := (parent (tips 3)).append (parent (tips 1))
private def twoAndTwo : CutForest := (parent (tips 2)).append (parent (tips 2))

example : threeAndOne.width 0 = 2 ∧ twoAndTwo.width 0 = 2 ∧
    threeAndOne.width 1 = 4 ∧ twoAndTwo.width 1 = 4 ∧ threeAndOne ≠ twoAndTwo := by decide

-- Pruning an extinct family deletes its parent rather than recording a spurious tip.
example : (parent nil).append (parent (tips 2)) = parent (tips 2) := rfl

-- A single surviving family may split again; it may not disappear at the intermediate cut.
example : (parent (parent (tips 2))).width 1 = 1 ∧ (parent (parent (tips 2))).width 2 = 2 := by
  decide

-- Extinction at time t has positive probability; keeping zero founders produces no tips.
example (μ : Measure CutForest) : forestPower μ 0 = Measure.dirac nil := rfl

-- At the BD observation time a single extant individual is certainly a tip.
example (b d T : ℝ) : bdFounder b d T [] T = Measure.dirac (tips 1) := by
  ext A hA
  rw [bdFounder, Measure.sum_apply _ hA, tsum_eq_single 1]
  · simp [LinearBirthDeath.prob_zero_time]
  · intro n hn
    simp [LinearBirthDeath.prob_zero_time, hn]

-- After survival conditioning in the critical case the rate depends on the distance to t,
-- not just the fixed cutoff lag (here s = 1, t = 4, u = 2).
/-- The critical two-cut reconstruction has not yet reached its unpruned rate. -/
public theorem critical_before_cutoff :
    birthRate 0 1 * (1 - LinearBirthDeath.extinctionProb 1 1 (4-1-2)) = 1/2 ∧
    birthRate 0 1 ≠ 1/2 := by
  norm_num [(critical_rates 1).1, LinearBirthDeath.extinctionProb]

-- Off criticality the running death rate may exceed the birth rate; both are positive.
example : 0 < birthRate (-1) 2 ∧ birthRate (-1) 2 < deathRate (-1) 2 := by
  have hp := rates_pos (-1) (by norm_num : (0:ℝ) < 2)
  have hg := (rates_parameters (-1) (by norm_num : (0:ℝ) < 2)).1
  exact ⟨hp.1, by linarith⟩

example : deathRate 1 2 < birthRate 1 2 := by
  have hg := (rates_parameters 1 (by norm_num : (0:ℝ) < 2)).1
  linarith

-- A Feller forest with no intermediate cut counts precisely the surviving Poisson founders.
example (x : ℝ≥0) : fellerForest 0 1 [] 0 x = (poissonMeasure (2*x)).map tips := by
  simp only [fellerForest, FellerBranchingDiffusion.clusterMean, FellerBranchingDiffusion.growth,
    ↓reduceIte, sub_zero, exp_zero, mul_one]
  congr 2
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by positivity)]
  push_cast
  ring

-- At unit elapsed time with constant rate log 2, the conditional two-cut forest with
-- one root and exactly two children has probability 1/4, not a count-only condition.
private theorem parent_tips_eq_two (n : ℕ) : parent (tips (n+1)) = parent (tips 2) ↔ n = 1 := by
  have hw (j : ℕ) : (parent (tips (j+1))).width 1 = j+1 := by
    change (1 + (tips j).width 0) + 0 = j+1
    simp [Nat.add_comm]
  refine ⟨fun h => ?_, fun h => by subst n; rfl⟩
  have hwidth := congrArg (fun f : CutForest => f.width 1) h
  change (parent (tips (n+1))).width 1 = (parent (tips (1+1))).width 1 at hwidth
  rw [hw, hw] at hwidth
  omega

example : yuleFounder (fun _ => log 2) [1] 0 {parent (tips 2)} = 1/4 := by
  let p : unitInterval := ⟨1/2, by norm_num, by norm_num⟩
  have hp : p ≠ 0 := fun h => by
    have := congrArg (fun z : unitInterval => (z : ℝ)) h
    norm_num [p] at this
  have hclock : clockSuccess (fun _ => log 2) 0 1 = p := by
    apply Subtype.ext
    simp [clockSuccess, p, max_eq_right (log_nonneg (by norm_num : (1:ℝ) ≤ 2)), exp_neg,
      exp_log (by norm_num : (0:ℝ) < 2), one_div]
  have hpre : (fun n : ℕ => parent (tips (n+1))) ⁻¹' {parent (tips 2)} = {1} := by
    ext n; exact parent_tips_eq_two n
  rw [yuleFounder_one_cut, hclock, Measure.map_apply Measurable.of_discrete
    (measurableSet_singleton _), hpre, geometricMeasure_singleton hp]
  norm_num [p, ENNReal.ofReal_div_of_pos]
-- A pure-birth lineage with no later cuts remains a single tip, for any clock.
example (r : ℝ → ℝ) : yuleFounder r [] 0 = Measure.dirac (tips 1) := rfl

end MathlibExtTest.Probability.FellerGenealogy
