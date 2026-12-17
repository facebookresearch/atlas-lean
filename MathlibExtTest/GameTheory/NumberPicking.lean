/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NumberPicking
import Mathlib.Tactic

/-!
**Payoff signs and an opponent with infinite support.**
The higher adjacent pick wins one unit, but a pick two higher loses two. Against an
independent opponent drawing positive integer $j$ with probability $2^{-j}$, the optimal
row law earns $13/64$, strictly more than the game value.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 2.14, p. 52, for the game and its optimization
question; the geometric opponent and exact test values are derived here. -/

namespace MathlibExtTest.GameTheory.NumberPicking

open MathlibExt.GameTheory.NumberPicking

example : payoff 9 8 = 1 ∧ payoff 9 7 = -2 ∧ payoff 9 9 = 0 := by norm_num [payoff]

private noncomputable def geometric : Law where
  mass i := (1 / 2 : ℝ) ^ i.val
  nonneg i := by positivity
  total := by
    apply Equiv.pnatEquivNat.symm.hasSum_iff.mp
    change HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) 1
    have h := (hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_right (1 / 2)
    simpa only [pow_succ, show ((1 - (1 / 2 : ℝ))⁻¹ * (1 / 2)) = 1 by norm_num] using h

example : (∀ i : ℕ+, 0 < geometric.mass i) ∧ expected optimal geometric = 13 / 64 := by
  constructor
  · intro i; dsimp [geometric]; positivity
  · rw [expected_against_law]; norm_num [geometric]

end MathlibExtTest.GameTheory.NumberPicking
