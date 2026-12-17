/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NearestMeanEquilibria
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.NearestMeanEquilibria

open MathlibExt.GameTheory.NearestMean Finset

-- Labels 0,1,2 represent submissions 1,2,3. Four tied players need not make an equilibrium:
-- at (1,1,3,3), changing a single 1 to 2 takes its owner from a quarter to the whole prize.
private def split : Fin 4 → Fin 3 := ![0, 0, 2, 2]
private def changed : Fin 4 → Fin 3 := ![1, 0, 2, 2]

private lemma split_mean : mean split = 2 := by norm_num [mean, Fin.sum_univ_four, split]
private lemma changed_mean : mean changed = 9 / 4 := by norm_num [mean, Fin.sum_univ_four, changed]

private lemma split_winners : winners split = univ := by
  classical
  apply eq_univ_of_forall; intro i
  simp only [winners, mem_filter, mem_univ, true_and, split_mean]
  intro j; fin_cases i <;> fin_cases j <;> norm_num [split]

private lemma changed_winners : winners changed = {0} := by
  classical
  ext i
  simp only [winners, mem_filter, mem_univ, true_and, changed_mean, mem_singleton]
  fin_cases i <;> simp [Fin.forall_fin_succ, changed] <;> norm_num

example : (game 4 2).payoff 0 split = 1 / 4 ∧
    (game 4 2).payoff 0 (Function.update split 0 1) = 1 ∧ ¬ (game 4 2).IsNash split := by
  have hu : Function.update split 0 1 = changed := by decide
  have hs : (game 4 2).payoff 0 split = 1 / 4 := by norm_num [game, split_winners]
  have hd : (game 4 2).payoff 0 (Function.update split 0 1) = 1 := by
    rw [hu]; norm_num [game, changed_winners]
  refine ⟨hs, hd, fun h => ?_⟩
  have H := ((game 4 2).isNash_iff_update_le split).mp h 0 1
  rw [hs, hd] at H; norm_num at H

-- At population two, even distinct endpoints 1 and 100 are a Nash equilibrium.
example : (game 2 99).IsNash ![0, 99] ∧ (game 2 99).payoff 0 ![0, 99] = 1 / 2 :=
  ⟨(two_player _).2, (two_player _).1 0⟩

-- A single allowed action, a lone player, and a choice at the upper endpoint.
example : (game 3 0).IsNash (fun _ => 0) ∧ (game 1 99).payoff 0 (fun _ => 99) = 1 := by
  refine ⟨(isNash_iff_consensus (by decide) _).mpr (fun _ _ => rfl), ?_⟩
  norm_num [(consensus_solution (n := 1) (by decide) 99).2 0]

end MathlibExtTest.GameTheory.NearestMeanEquilibria
