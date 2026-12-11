/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.GameTheory.DominoStrip
import Mathlib.Tactic

/-!
**Checking the center, a reflected reply, and an odd strip.**
For a strip of length eight, the middle placement starts at three and a later opponent
placement at one can be answered at five. No wraparound is legal. On a strip of length
five the all-free board loses, so the even-length guarantee does not extend to every odd size.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.8, p. 33, for the game; these examples and
boundary outcomes are verified here. -/

namespace MathlibExtTest.GameTheory.DominoStrip

open MathlibExt.GameTheory.DominoStrip Finset

example (k : ℕ) (hk : 0 < k) : loses (2 * k) (range (2 * k)) = false := by
  obtain ⟨legalMove, replyLoses⟩ := middle_wins k hk
  apply Bool.eq_false_iff.mpr
  exact fun h => (loses_iff ..).mp h _ legalMove replyLoses

example : let S := cover (range 8) 3
    legal 8 S 1 ∧ legal 8 (cover S 1) 5 ∧
      cover (cover S 1) 5 = {0, 7} ∧ ¬ legal 8 {0, 7} 7 := by decide +kernel

example : loses 5 (range 5) = true ∧ loses 0 ∅ = true := by decide +kernel

end MathlibExtTest.GameTheory.DominoStrip
