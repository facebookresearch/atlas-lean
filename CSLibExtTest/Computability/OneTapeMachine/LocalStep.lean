/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.OneTapeMachine.LocalStep

open CSLibExt.Computability.OneTapeMachine

namespace CSLibExtTest.Computability.OneTapeMachine.LocalStep

private def machine : Machine where
  extraSymbols := 0
  extraStates := 2
  transition q s :=
    if q = 0 then (3, 2, .left)
    else if q = 3 ∧ s = 0 then (4, 1, .right)
    else if q = 4 ∧ s = 2 then (2, 0, .stay)
    else (1, 2, .left)

private def readAt (t : ℕ) (i : ℤ) : MarkedSymbol machine :=
  (stepAutomaton machine).globalTrans^[t] (encodeRow (initial machine [false])) (fun _ => i)

-- Write over the input and cross zero to the blank on its left.
example : readAt 1 0 = (2, none) ∧ readAt 1 (-1) = (0, some 3) := by decide

-- Write on the negative half-tape, then return to the previously written symbol.
example : readAt 2 (-1) = (1, none) ∧ readAt 2 0 = (2, some 4) := by decide

-- Erase, stay, and reject. The next tick must not apply the transition table again.
example : readAt 3 0 = (0, some 2) ∧ readAt 4 0 = (0, some 2) ∧ readAt 4 (-1) = (1, none) := by
  decide

-- With a left endpoint, the first write still happens but the head stays on the new symbol.
example : markedCell (leftBoundedStep machine (initial machine [false])) 0 = (2, some 3) ∧
    localStep machine (0, none) (1, some 0) (0, none) true = (2, some 3) := by decide

-- Both absorbing states ignore even a transition table that would move them left.
example (s : Fin 3) :
    localStep machine (0, none) (s, some 1) (2, none) = (s, some 1) ∧
    localStep machine (0, none) (s, some 2) (2, none) = (s, some 2) := by
  exact ⟨rfl, rfl⟩

end CSLibExtTest.Computability.OneTapeMachine.LocalStep
