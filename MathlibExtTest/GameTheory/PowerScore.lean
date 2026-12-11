/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.PowerScore
import Mathlib.Tactic

open MathlibExt.GameTheory ProperScoring PowerScore Regret Filter
open scoped Topology

namespace MathlibExtTest.GameTheory.PowerScore

-- A nonintegral exponent: at a uniform four-outcome report, raw and normalized scores differ.
example (i : Fin 4) : let q : Fin 4 → ℝ := fun _ => 1 / 4
    score (3 / 2) q i = 1 / 2 ∧ normalized (3 / 2) q i = -1 := by
  intro q
  have half : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num)]; norm_num
  have three : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one (by norm_num), half]; norm_num
  norm_num [score, normalized, q, half, three]

-- At exponent three, an extreme binary report loses three quarters under a uniform belief.
example : let p : Bool → ℝ := fun _ => 1 / 2
    let q : Bool → ℝ := fun b => if b then 1 else 0
    expectedScore Bool (score 3) p p = 1 / 4 ∧
    expectedScore Bool (score 3) p p - expectedScore Bool (score 3) p q = 3 / 4 := by
  intro p q
  have r (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := Real.rpow_natCast x 3
  norm_num [p, q, score, expectedScore, Fintype.sum_bool, Real.rpow_two, r]

-- Both limits concern a single fixed forecast: a zero elsewhere does not obstruct the log
-- limit on its positive support, but the outcome declared impossible has no finite limit.
example : let q : Fin 3 → ℝ := ![0, 1 / 4, 3 / 4]
    Tendsto (fun a : ℝ => normalized a q 1) (𝓝[>] 1) (𝓝 (Real.log (1 / 4))) ∧
    Tendsto (fun a : ℝ => normalized a q 0) (𝓝[>] 1) atBot := by
  intro q; have hq : IsSimplex q := (isSimplex_iff _).mpr ⟨?_, ?_⟩
  · exact ⟨(limit_at_positive q hq 1 (by norm_num [q])).2, (limit_at_zero q hq 0 rfl).2⟩
  · intro i; fin_cases i <;> norm_num [q]
  · norm_num [q, Fin.sum_univ_three]

#print axioms MathlibExt.GameTheory.PowerScore.regret_identity
#print axioms MathlibExt.GameTheory.PowerScore.strictlyProper
#print axioms MathlibExt.GameTheory.PowerScore.limit_at_positive
#print axioms MathlibExt.GameTheory.PowerScore.limit_at_zero

end MathlibExtTest.GameTheory.PowerScore
