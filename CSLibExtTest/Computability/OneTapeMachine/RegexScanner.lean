/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.OneTapeMachine.RegexScanner
meta import CSLibExt.Computability.OneTapeMachine.RegexScanner

open CSLibExt.Computability.OneTapeMachine

private def snap (e : RegularExpression Bool) (w : List Bool) (t : ℕ) : ℕ × ℤ × List ℕ :=
  let c := run (regexScanner e) w t
  (c.state.val, c.head, (List.range (w.length + 2)).map fun i => (c.tape ((i : ℤ) - 1)).val)

-- A singleton language: containing the right symbol is not enough.
#guard snap (.char true) [false, true] 3 == (2, 2, [0, 1, 2, 0])
#guard snap (.char true) [true] 2 == (1, 1, [0, 2, 0])
#guard snap .epsilon [] 0 == (0, 0, [0, 0])
#guard snap .epsilon [] 1 == (1, 0, [0, 0])
#guard snap .zero [] 1 == (2, 0, [0, 0])

-- Any number of zeroes followed by one bit of either value, including zero zeroes.
private def sample : RegularExpression Bool :=
  .comp (.star (.char false)) (.plus (.char true) (.char false))
#guard snap sample [false, false, true] 4 == (1, 3, [0, 1, 1, 2, 0])
#guard snap sample [true, false] 3 == (2, 2, [0, 2, 1, 0])
#guard (snap sample [false, false, true] 3).1 > 2

example (e : RegularExpression Bool) : DecidesWithin (regexScanner e) e.matches' (· + 1) := by
  intro w
  obtain ⟨halt, verdict, _⟩ := (regexScanner_exact e w).2
  exact ⟨w.length + 1, le_rfl, halt, verdict⟩
