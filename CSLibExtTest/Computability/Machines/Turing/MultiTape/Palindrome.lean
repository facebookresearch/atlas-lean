/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.Turing.MultiTape.Palindrome
meta import CSLibExt.Computability.Machines.Turing.MultiTape.Palindrome

open Turing Turing.MultiTapeTM

-- Use the executable version of the native action semantics, not a list-level checker.
private def after (w : List Bool) (t : ℕ) :=
  (Cslib.Turing.MultiTapeTM.stepWith (fun _q _s => palindromeAction _q))^[t] (palindromeStart w)

example (w : List Bool) (t : ℕ) : twoTapePalindrome.runFrom (palindromeStart w) t = after w t :=
  Cslib.Turing.MultiTapeTM.runFrom_ofTr _ _ _ _

private def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun w => [true :: w, false :: w]

-- Check both the decision label and the first halted configuration, including the scratch-cell
-- verdict and the empty output port. Covers every word of length at most eight.
#guard (List.range 9).all fun n => (words n).all fun w =>
  let v := w == w.reverse
  let decision := after w (3 * n + 3)
  let terminal := after w (3 * n + 4)
  decision.state == some (if v then 4 else 5) && terminal.state.isNone &&
    terminal.workTapes 1 n == some v && terminal.output.isEmpty

-- Rewinding is independent: the first head stays put while the second moves left.
#guard let c := after [true, false, false, true, true] 8
       c.state == some 1 && c.workTapePos 0 == 4 && c.workTapePos 1 == 2
