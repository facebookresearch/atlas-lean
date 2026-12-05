/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.GameTheory.CyclicRecommendation
import MathlibExt.GameTheory.ApproximateCorrelatedSmoothness

/-! # Lab: identify the comparator before reporting an error tolerance

Run `lake env lean docs/teaching/examples/RepeatedMoveGames.lean` from the project root.
The same observed recommendations give three different sharp error thresholds.
-/

open Finset
open MathlibExt.GameTheory.NoRegretDynamics
open MathlibExt.GameTheory.CorrelatedEquilibrium
open MathlibExt.GameTheory.CyclicRecommendation

namespace RepeatedMoveGamesLab

-- Exercise 1: for this law, zero is the *smallest* valid external tolerance.
example (ε : ℝ) : IsCoarseCorrelatedEq gameCost diagonalLaw ε ↔ 0 ≤ ε := by
  constructor
  · intro h
    have hz := h.2 1 0
    simpa [gameCost] using hz
  · intro hε
    refine ⟨isDistribution_empirical diagonalPlay, fun i a => ?_⟩
    have h := isCoarseCorrelatedEq_diagonalLaw.2 i a
    linarith

-- Exercise 2: internal CE error is unconditioned. The worst pair earns one on just one atom.
example (ε : ℝ) : IsCorrelatedEq gameCost diagonalLaw ε ↔ 1 / 3 ≤ ε := by
  constructor
  · intro h
    simpa only [expected_single_switch] using h.2 0 0 (0 + 1)
  · intro hε
    refine ⟨isDistribution_empirical diagonalPlay, fun i a b => ?_⟩
    apply le_trans _ hε
    rw [diagonalLaw_expectation]
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      norm_num [diagonalPlay, switchGain, gameCost, Function.update, rowPayoff]

-- Exercise 3: use the native all-map predicate on *both* players. Column's cost is always zero.
example (ε : ℝ) : IsSwitchingCorrelatedEq gameCost diagonalLaw (fun _ => ε) ↔ 1 ≤ ε := by
  have row (φ : Fin 3 → Fin 3) :
      (∑ s, diagonalLaw s * gameCost 0 s ≤
        (∑ s, diagonalLaw s * gameCost 0 (Function.update s 0 (φ (s 0)))) + ε) ↔
      (∑ s, diagonalLaw s * rowPayoff (φ (s 0)) (s 1)) -
        (∑ s, diagonalLaw s * rowPayoff (s 0) (s 1)) ≤ ε := by
    simp [gameCost, Function.update, mul_neg, sum_neg_distrib]
  constructor
  · intro h
    simpa only [cyclic_gain] using (row (· + 1)).mp (h.2 0 (· + 1))
  · intro hε
    refine ⟨isDistribution_empirical diagonalPlay, fun i φ => ?_⟩
    fin_cases i
    · exact (row φ).mpr ((cyclic_max_gain.2 ⟨φ, rfl⟩).trans hε)
    · simpa [gameCost] using (show (0 : ℝ) ≤ ε by linarith)

end RepeatedMoveGamesLab
