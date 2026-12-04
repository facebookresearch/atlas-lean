/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.RegretMatchingCyclic

/-! Import-client tests for `MathlibExt.GameTheory.RegretMatchingCyclic`. -/

namespace MathlibExtTest.RegretMatchingCyclic

open MathlibExt.GameTheory.CyclicRecommendation
open MathlibExt.GameTheory.RegretMatchingWanted (regretMatching)
open MathlibExt.GameTheory.CorrelatedEquilibrium (condRegret)

/-- The three transition probabilities are nonnegative and add up to `1`. -/
example : (∀ k, 0 ≤ regretMatching (S := fun _ : Fin 2 => Fin 3) gameCost 9 diagonalPlay 0 k) ∧
    ∑ k, regretMatching (S := fun _ : Fin 2 => Fin 3) gameCost 9 diagonalPlay 0 k = 1 := by
  obtain ⟨h0, h1, h2⟩ := regretMatching_diagonalPlay
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2] <;> norm_num
  · rw [Fin.sum_univ_three, h0, h1, h2]; norm_num

/-- External regret zero, conditional regret positive: no-external-regret does not give
no-conditional-regret, with three actions. -/
example : (∀ a, MathlibExt.GameTheory.NoRegretDynamics.regret (S := fun _ : Fin 2 => Fin 3)
    gameCost diagonalPlay 0 a = 0) ∧
      0 < condRegret (S := fun _ : Fin 2 => Fin 3) gameCost diagonalPlay 0 2 0 :=
  ⟨regret_diagonalPlay, by rw [condRegret_diagonalPlay_two_zero]; norm_num⟩

end MathlibExtTest.RegretMatchingCyclic
