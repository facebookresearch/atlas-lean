/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.ProperScoringEReal
import Mathlib.Tactic.NormNum

/-!
# Tests for proper scoring rules with extended-real scores

Convention and instance checks: a zero weight contributes `0` against `⊥`,
a positive weight on a `⊥` score gives `⊥`; the logarithmic rule scores the
report `(1, 0)` at `⊥` under the belief `(1/2, 1/2)`; a real-valued rule
embeds with its real expected scores; the quadratic rule's embedding is
strictly proper in the extended sense.
-/

open MathlibExt.GameTheory.ProperScoring
open MathlibExt.GameTheory.ProperScoring.ERealScoringRule
open MathlibExt.GameTheory.Regret (IsSimplex)

-- A zero weight contributes `0` against `⊥`.
example : (0 : EReal) * ⊥ = 0 := zero_mul _

-- A positive weight on `⊥` contributes `⊥`.
example : ((1 / 2 : ℝ) : EReal) * ⊥ = ⊥ := EReal.coe_mul_bot_of_pos (by norm_num)

/-- The uniform distribution on two outcomes. -/
example : IsSimplex (fun _ : Fin 2 => (1 : ℝ) / 2) := by
  rw [MathlibExt.GameTheory.Regret.isSimplex_iff]
  constructor
  · intro i; norm_num
  · simp

-- The extended logarithmic rule scores `(1, 0)` at `⊥` under `(1/2, 1/2)`.
example : ERealScoringRule.expectedScore (Fin 2) (logRule (Fin 2)) (fun _ => 1 / 2)
    (fun i => if i = 0 then 1 else 0) = ⊥ := by
  rw [expectedScore_logRule_eq_bot_iff]
  · exact ⟨1, by norm_num, by simp⟩
  · rw [MathlibExt.GameTheory.Regret.isSimplex_iff]
    constructor
    · intro i; norm_num
    · simp
  · rw [MathlibExt.GameTheory.Regret.isSimplex_iff]
    constructor
    · intro i
      by_cases hi : i = 0 <;> simp [hi]
    · simp

-- The embedded quadratic rule's expected score is the real one: the uniform belief
-- reporting uniformly on two outcomes scores `1/4`.
example : ERealScoringRule.expectedScore (Fin 2) (ofReal (Fin 2) (quadraticRule (Fin 2)))
    (fun _ => 1 / 2) (fun _ => 1 / 2) = ((1 / 4 : ℝ) : EReal) := by
  rw [expectedScore_ofReal]
  simp only [MathlibExt.GameTheory.ProperScoring.expectedScore, quadraticRule, Fin.sum_univ_two]
  norm_num

-- The embedded real quadratic rule is strictly proper in the extended sense.
example : IsStrictlyProper (Fin 3) (ofReal (Fin 3) (quadraticRule (Fin 3))) :=
  (isStrictlyProper_ofReal_iff (Fin 3) (quadraticRule (Fin 3))).mpr
    (quadraticRule_isStrictlyProper (Fin 3))

-- The extended logarithmic rule is regular.
example : IsRegular (Fin 2) (logRule (Fin 2)) := isRegular_logRule (Fin 2)
