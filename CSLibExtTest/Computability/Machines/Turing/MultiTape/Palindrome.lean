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
  (Cslib.Turing.MultiTapeTM.stepWith palindromeAction)^[t] (Cfg.init (k := 1) (0 : Fin 4) w)

example (w : List Bool) (t : ℕ) :
    twoTapePalindrome.runFrom (twoTapePalindrome.initCfg w) t = after w t :=
  Cslib.Turing.MultiTapeTM.runFrom_ofTr _ _ _ _

private def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun w => [true :: w, false :: w]

-- Check that the machine is still running one step before the clock and has halted at it with the
-- one-bit verdict on the output tape. Covers every word of length at most eight.
#guard (List.range 9).all fun n => (words n).all fun w =>
  let v := w == w.reverse
  let before := after w (3 * n + 2)
  let terminal := after w (3 * n + 3)
  before.state.isSome && before.output.isEmpty && terminal.state.isNone &&
    terminal.output == [v]

-- Rewinding moves only the input head: the work head stays on the last copied cell.
#guard let c := after [true, false, false, true, true] 8
       c.state == some 1 && c.inputPos.val == 3 && c.workTapePos 0 == 4

-- The decision statement and the linear time bound in the model's own form.
example : Cslib.Turing.MultiTapeTM.Decides twoTapePalindrome {w | w.Palindrome} :=
  twoTapePalindrome_decides

example : {w : List Bool | w.Palindrome} ∈ Cslib.Turing.MultiTapeTM.DTIME (fun n => n) :=
  palindromes_mem_DTIME
