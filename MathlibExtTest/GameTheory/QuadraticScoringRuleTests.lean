/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.QuadraticScoringRule

/-!
# Tests for the quadratic scoring rule

Reporting the belief maximizes the expected quadratic score on two outcomes, and the score
`1 + 2 S` takes values in `[-1, 3]` on probability vectors.
-/

open MathlibExt.GameTheory.ProperScoring
open MathlibExt.GameTheory.Regret (IsSimplex)

namespace MathlibExtTest.GameTheory.QuadraticScoringRuleTests

example (p q : Fin 2 → ℝ) (hp : IsSimplex p) (hq : IsSimplex q) :
    expectedScore (Fin 2) (fun r ω => 2 * r ω - ∑ ω', r ω' ^ 2) p q ≤
      expectedScore (Fin 2) (fun r ω => 2 * r ω - ∑ ω', r ω' ^ 2) p p :=
  (quadraticScore_isStrictlyProper (Fin 2)).1.1 p q hp hq

example (p : Fin 3 → ℝ) (hp : IsSimplex p) (ω : Fin 3) :
    1 + 2 * (2 * p ω - ∑ ω', p ω' ^ 2) ≤ 3 := by
  have h := ((quadraticScore_isStrictlyProper (Fin 3)).2.2.2 1 2 two_pos).2 p hp ω
  linarith [h.2]

end MathlibExtTest.GameTheory.QuadraticScoringRuleTests
