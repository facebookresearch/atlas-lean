/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.OneTapeMachine.SquareWordDecider
meta import CSLibExt.Computability.OneTapeMachine.SquareWordDecider

open CSLibExt.Computability.OneTapeMachine

private def finalState (w : List Bool) : ℕ :=
  (run squareWordDecider w ((w.length + 2) * (2 * w.length + 4))).state.val

-- Equal halves need not be palindromes, and being a palindrome is not sufficient.
#guard finalState [false, false, true, false, false, true] == 1
#guard finalState [false, true, true, false] == 2
#guard finalState [] == 1
#guard finalState [true] == 2

private def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun w => [false :: w, true :: w]

#guard (List.range 9).all fun n => (words n).all fun w =>
  let half := w.take (n / 2)
  finalState w == (if w == half ++ half then 1 else 2)

example (u : List Bool) : ∃ t, (run squareWordDecider (u ++ u) t).state = 1 := by
  obtain ⟨t, _, _, h⟩ := squareWordDecider_decidesWithin (u ++ u)
  exact ⟨t, h.mpr ⟨u, rfl⟩⟩
