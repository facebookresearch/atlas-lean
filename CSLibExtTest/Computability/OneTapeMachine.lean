/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.OneTapeMachine

@[expose] public section

open CSLibExt.Computability.OneTapeMachine

namespace CSLibExtTest.Computability.OneTapeMachine

/-- A machine that, from any state and symbol, writes the input symbol of `true`, moves right
and accepts. -/
def M : Machine where
  extraSymbols := 0
  extraStates := 0
  transition _ _ := (1, 2, .right)

example : Move.left.displacement = -1 ∧ Move.stay.displacement = 0 ∧
    Move.right.displacement = 1 := by decide

example : inputSymbol M false = 1 ∧ inputSymbol M true = 2 := by decide

/-- The initial configuration: state `0`, head at `0`, the input from position `0`, blanks
elsewhere. -/
example : (initial M [false, true]).state = 0 ∧ (initial M [false, true]).head = 0 ∧
    (initial M [false, true]).tape 0 = 1 ∧ (initial M [false, true]).tape 1 = 2 ∧
    (initial M [false, true]).tape 2 = 0 ∧ (initial M [false, true]).tape (-1) = 0 := by decide

/-- A transition writes at the old head position and then moves: after one step the old cell
holds the written symbol, the head is at `1`, and the cell under the new head is unchanged. -/
example : (step M (initial M [false, false])).tape 0 = 2 ∧
    (step M (initial M [false, false])).tape 1 = 1 ∧
    (step M (initial M [false, false])).head = 1 ∧
    (step M (initial M [false, false])).state = 1 := by decide

/-- A step from the accepting state changes nothing. -/
example (head : ℤ) (tape : ℤ → Fin 3) :
    step M ⟨1, head, tape⟩ = ⟨1, head, tape⟩ := step_of_halted M (Or.inl rfl)

/-- A step from the rejecting state changes nothing. -/
example (head : ℤ) (tape : ℤ → Fin 3) :
    step M ⟨2, head, tape⟩ = ⟨2, head, tape⟩ := step_of_halted M (Or.inr rfl)

/-- A configuration in a non-halting state is not halted. -/
example (head : ℤ) (tape : ℤ → Fin 3) : ¬ Halted (M := M) ⟨0, head, tape⟩ := by
  simp [Halted]

/-- Runs iterate steps: after one step on `[true]` the machine accepts and represents `[true]`,
while after zero steps it is in the initial state. -/
example : (run M [true] 1).state = 1 ∧ Output (run M [true] 1) [true] :=
  ⟨by decide, by unfold Output; decide⟩

example : (run M [true] 0).state = 0 := by decide

end CSLibExtTest.Computability.OneTapeMachine
