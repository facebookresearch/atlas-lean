/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SplitCoordination
import Mathlib.Tactic

open Convexity MathlibExt.GameTheory SplitCoordination LemkeHowsonWanted TwoByTwo
open CorrelatedEquilibrium (IsCorrelatedEq switchGain)
open NoRegretDynamics (IsCoarseCorrelatedEq IsDistribution)

namespace MathlibExtTest.GameTheory.SplitCoordination

-- Check row and column probability conventions against the two different preferred outcomes.
example : let x := firstProbEquiv.symm ⟨4 / 5, by constructor <;> norm_num⟩
    let y := firstProbEquiv.symm ⟨1 / 5, by constructor <;> norm_num⟩
    IsBimatrixNash (fun r c => -cost (1 : Fin 2) 0 ![r, c])
      (fun r c => -cost (1 : Fin 2) 1 ![r, c]) x y := by
  intro x y; apply (independent_iff x y).mpr; norm_num [x, y]

-- All parameter values have the same physical law, not just the same expected payoffs.
example (t : ℝ) : aggregate (signal t) = aggregate (signal 0) := by
  funext s; norm_num [aggregate, signal]

-- At t = 0 the labels are obedient; at an interior t, exact coarse obedience persists but
-- the recommendation-specific tolerance is a positive number and is attained inclusively.
example : IsCorrelatedEq (cost (2 : Fin 3)) (signal 0) 0 ∧
    IsCoarseCorrelatedEq (cost (2 : Fin 3)) (signal (1 / 12)) 0 ∧
    IsCorrelatedEq (cost (2 : Fin 3)) (signal (1 / 12)) (1 / 3) ∧
    ¬ IsCorrelatedEq (cost (2 : Fin 3)) (signal (1 / 12)) (1 / 4) := by
  refine ⟨(signal_slack 0 0 (by constructor <;> norm_num)).2.mpr (by norm_num), ?_, ?_, ?_⟩
  · exact (signal_slack (1 / 12) 0 (by constructor <;> norm_num)).1
  · exact (signal_slack (1 / 12) _ (by constructor <;> norm_num)).2.mpr (by norm_num)
  · exact mt (signal_slack (1 / 12) _ (by constructor <;> norm_num)).2.mp (by norm_num)

-- At the extremal law, the row player can switch label zero to baseball on its own signal:
-- this gains one on an event of probability two thirds, not two thirds conditionally.
example : ∑ s, signal (1 / 6) s * switchGain (cost (2 : Fin 3)) 0 0 2 s = 2 / 3 := by
  rw [← (piFinTwoEquiv fun _ => Fin 3).symm.sum_comp, Fintype.sum_prod_type]
  norm_num [signal, switchGain, cost, Function.update, Fin.sum_univ_three, piFinTwoEquiv_symm_apply]

#print axioms MathlibExt.GameTheory.SplitCoordination.binary_coarse_iff
#print axioms MathlibExt.GameTheory.SplitCoordination.coarse_iff_merged
#print axioms MathlibExt.GameTheory.SplitCoordination.signal_slack
#print axioms MathlibExt.GameTheory.SplitCoordination.uniform_slack

end MathlibExtTest.GameTheory.SplitCoordination
