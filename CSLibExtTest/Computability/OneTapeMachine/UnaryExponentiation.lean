/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.OneTapeMachine.UnaryExponentiation
meta import CSLibExt.Computability.OneTapeMachine.UnaryExponentiation

open CSLibExt.Computability.OneTapeMachine

private def snapshot (n t width : ℕ) : ℕ × ℤ × List ℕ :=
  let c := run unaryPowerWriter (List.replicate n true) t
  (c.state.val, c.head, (List.range width).map fun i => (c.tape ((i : ℤ) - 1)).val)

-- The windows begin at -1. Include the first blank beyond the output in each check.
#guard snapshot 0 4 3 == (1, 0, [0, 2, 0])
#guard snapshot 1 10 4 == (1, 0, [0, 2, 2, 0])
#guard snapshot 3 66 10 == (1, 0, 0 :: List.replicate 8 2 ++ [0])
#guard snapshot 4 212 18 == (1, 0, 0 :: List.replicate 16 2 ++ [0])

example : ∃ t, run unaryPowerWriter [] t = {initial unaryPowerWriter [true] with state := 1} := by
  simpa using unaryPowerWriter_correct 0
