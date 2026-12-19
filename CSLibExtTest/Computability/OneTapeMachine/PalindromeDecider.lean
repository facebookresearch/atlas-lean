/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.OneTapeMachine.PalindromeDecider
meta import CSLibExt.Computability.OneTapeMachine.PalindromeDecider

open CSLibExt.Computability.OneTapeMachine

private def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun w => [false :: w, true :: w]

-- Check the actual control state on every word of length at most six. This includes both
-- parities, mismatching inner bits behind a matching outer pair, and both one-bit centers.
#guard (List.range 7).all fun n => (words n).all fun w =>
  let q := (run palindromeDecider w ((n + 2) ^ 2)).state.val
  q == (if w == w.reverse then 1 else 2)

example : (run palindromeDecider [] 1).state = 1 := by decide

example (w : List Bool) (hw : ¬w.Palindrome) :
    ∃ t ≤ (w.length + 2) ^ 2, (run palindromeDecider w t).state = 2 := by
  obtain ⟨t, ht, halt, verdict⟩ := palindromeDecider_decidesWithin w
  exact ⟨t, ht, halt.resolve_left (fun ha => hw (verdict.mp ha))⟩
