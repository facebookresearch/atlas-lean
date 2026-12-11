/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SphericalForecast
import Mathlib.Tactic

open MathlibExt.GameTheory ProperScoring Regret SphericalForecast

namespace MathlibExtTest.GameTheory.SphericalForecast

-- Two nonparallel forecasts with rational Euclidean lengths: the normalization is not by mass.
example : let p : Fin 2 → ℝ := ![3 / 7, 4 / 7]
    let q : Fin 2 → ℝ := ![4 / 7, 3 / 7]
    expectedScore (Fin 2) score p q = 24 / 35 ∧
      expectedScore (Fin 2) score p p - expectedScore (Fin 2) score p q = 1 / 35 := by
  intro p q
  norm_num [p, q, expectedScore, score, Fin.sum_univ_two, Real.sqrt_div]

private noncomputable def split : Fin 3 → ℝ := ![1 / 4, 3 / 4, 0]
private theorem valid_split : IsSimplex split := (isSimplex_iff _).mpr ⟨
  fun i => by fin_cases i <;> norm_num [split], by norm_num [split, Fin.sum_univ_three]⟩

-- Both first outcomes are impossible. A report splitting its mass between them also minimizes.
example : let p : Fin 3 → ℝ := ![0, 0, 1]
    expectedScore (Fin 3) score p split = 0 := by
  intro p
  have hp : IsSimplex p := (isSimplex_iff _).mpr ⟨fun i => by fin_cases i <;> norm_num [p],
    by norm_num [p, Fin.sum_univ_three]⟩
  apply ((least_reward p hp 0 (by intro i; fin_cases i <;> norm_num [p])).2 split valid_split).mpr
  exact ⟨fun i => by fin_cases i <;> norm_num [p, split], Or.inl rfl⟩

-- If those same two least likely outcomes are positive, the same split is strictly above the
-- least score, despite putting no mass anywhere except on minimizers of the belief.
example : let p : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]
    1 / 4 < expectedScore (Fin 3) score p split := by
  intro p
  have hp : IsSimplex p := (isSimplex_iff _).mpr ⟨fun i => by fin_cases i <;> norm_num [p],
    by norm_num [p, Fin.sum_univ_three]⟩
  obtain ⟨least, h⟩ := least_reward p hp 0 (by intro i; fin_cases i <;> norm_num [p])
  refine lt_of_le_of_ne (least.2 ⟨split, valid_split, rfl⟩) ?_
  intro he
  rcases ((h split valid_split).mp he.symm).2 with hz | ⟨j, hj⟩
  · norm_num [p] at hz
  · fin_cases j <;> norm_num [split] at hj

#print axioms MathlibExt.GameTheory.SphericalForecast.expected_and_regret
#print axioms MathlibExt.GameTheory.SphericalForecast.strictlyProper
#print axioms MathlibExt.GameTheory.SphericalForecast.least_reward

end MathlibExtTest.GameTheory.SphericalForecast
