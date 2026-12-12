/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SkewGameStability
import Mathlib.Tactic

/-! A strict two-action winner and a cycle with three different prizes. -/

open MathlibExt.GameTheory.SkewGameStability MathlibExt.GameTheory.EvolutionaryGame
open MathlibExt.GameTheory.LemkeHowsonWanted Matrix Convexity

namespace MathlibExtTest.GameTheory.SkewGameStability

private def duel : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  if i = j then 0 else if i = 0 then 5 else -5

-- Skew symmetry alone does not rule out ESS: a pure resident can win strictly.
example : IsEvolutionarilyStable (bilinPayoff duel) (StdSimplex.single 0) := by
  have hsk : duelᵀ = -duel := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [duel]
  apply (isEvolutionarilyStable_iff_positive_pure hsk _).2
  intro i hi
  fin_cases i
  · exact (hi rfl).elim
  · rw [bilinPayoff_eq_left duel]
    norm_num [duel, StdSimplex.weights_single, Finsupp.single_apply, Fin.sum_univ_two]

private def prizes : Fin 3 → ℝ := ![2, 3, 6]

private theorem prizes_pos (i : Fin 3) : 0 < prizes i := by
  fin_cases i <;> norm_num [prizes]

private noncomputable def resident := StdSimplex.normalize prizes (fun i => (prizes_pos i).le)

example : resident.weights 0 = 2 / 11 ∧ resident.weights 1 = 3 / 11 ∧ resident.weights 2 = 6 / 11 := by
  have hs : 0 < ∑ i, prizes i := by norm_num [Fin.sum_univ_three, prizes]
  simp only [resident, StdSimplex.normalize_weights, StdSimplex.normalizeWeights_of_pos hs]
  norm_num [Fin.sum_univ_three, prizes]

example : (symmetricGame (bilinPayoff (cycle prizes))).IsNash (fun _ => resident) ∧
    ¬ IsEvolutionarilyStable (bilinPayoff (cycle prizes)) resident := by
  obtain ⟨hn, he⟩ := cycle_nash_iff_and_not_ess prizes prizes_pos resident
  exact ⟨hn.2 rfl, he⟩

#print axioms MathlibExt.GameTheory.SkewGameStability.isEvolutionarilyStable_iff_positive_pure
#print axioms MathlibExt.GameTheory.SkewGameStability.equalStake_nash_iff_uniform_and_not_ess

end MathlibExtTest.GameTheory.SkewGameStability
