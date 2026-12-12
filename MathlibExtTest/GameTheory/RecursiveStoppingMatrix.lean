/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.RecursiveStoppingMatrix
import Mathlib.Tactic

/-!
**Final-stage freedom and a live continuation.**
At one round, a row probability of three quarters secures the value, while one quarter does
not. On two rounds a change only to the last column probability can change the expected
payoff. The early first-row, second-column entry is minus one regardless of later decisions.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.18, p. 53, supplies the payoff matrices;
these boundary choices and numerical continuation tests are verified here. -/

namespace MathlibExtTest.GameTheory.RecursiveStoppingMatrix

open MathlibExt.GameTheory.RecursiveStoppingMatrix

private noncomputable def threeQuarters : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
private noncomputable def quarter : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

example : (∀ q, value 0 ≤ play 0 threeQuarters q) ∧ ¬ ∀ q, value 0 ≤ play 0 quarter q := by
  rw [(optimal_iff 0 threeQuarters).1, (optimal_iff 0 quarter).1]
  norm_num [Form, threeQuarters, quarter]

example : play 1 (quarter, (1 : unitInterval)) (half, (1 : unitInterval)) = 0 ∧
    play 1 (quarter, (1 : unitInterval)) (half, (0 : unitInterval)) = -3 / 8 := by
  norm_num [play, quarter, half]

example :
    play 1 ((1 : unitInterval), (0 : unitInterval)) ((0 : unitInterval), (0 : unitInterval)) = -1 ∧
    play 0 (1 : unitInterval) (0 : unitInterval) = 0 := by norm_num [play]

example : play 4 (policy true 4) (policy false 4) = -2 / 3 := by rw [(saddle 4).1]; norm_num [value]

end MathlibExtTest.GameTheory.RecursiveStoppingMatrix
