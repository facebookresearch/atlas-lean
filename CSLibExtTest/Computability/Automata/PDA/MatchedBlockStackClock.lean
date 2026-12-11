/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.PDA.MatchedBlockStackClock

/-! # Accepting clocks and the two distinct kinds of stationary rejection -/

namespace CSLibExtTest.MatchedBlockClock

open MatchedBlockStack

-- The last bit removes the last marker. The bottom is popped only at the next (blank) step.
example : step^[4] (false,[false,false,true,true],[false]) = (true,[],[false]) ∧
    step^[5] (false,[false,false,true,true],[false]) = (true,[],[]) := by decide

-- A surplus zero on the stack gives an EOF self-loop. A zero after switching phase gives
-- a self-loop with input still remaining. Neither case should be conflated with a halt.
example : step^[6] (false,[false,false,true],[false]) = (true,[],[true,false]) ∧
    step^[6] (false,[false,true,false],[false]) = (true,[false],[false]) := by decide

example : step^[4] (false,[true],[false]) = (false,[true],[false]) := by decide

-- The general theorem also treats the empty input without a phase switch.
example (k : ℕ) : (step^[k] (false,[],[false])).2.2 = [] ↔ 1 ≤ k := by
  rw [halt_iff]
  simp

end CSLibExtTest.MatchedBlockClock
