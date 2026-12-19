/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.CheckingStackCounters

/-!
# Tests for checking stack automata with reversal-bounded counters

The test machine `oneLetter` has input alphabet `Fin 1`, stack alphabet `Fin 1`, one counter,
states `0` (initial) and `1` (final), reversal bound `0` and a single rule `oneRule`. In state `0`,
reading the letter `0` with the stack head on the bottom marker and the counter at zero, the rule
moves to state `1`, pushes `0`, increments the counter and moves the input head right.

* `oneLetter` accepts the word `[0]` in one step, and does not accept the empty word: there the
  input head starts on the right end-marker, so no rule applies, and the initial state is not
  final. It belongs to `DCSACM 1 1 1`, and the model `checkingStackCounterAutomata` gives it the
  same acceptance and membership.
* A counter that increases and then decreases makes one reversal: the step is legal with
  reversal bound `1` and has no successor with bound `0`.
* Once the checking stack is in reading mode it can no longer push, while a stack in writing
  mode may move its head down and enter reading mode.
-/

@[expose] public section

namespace CheckingStackCountersTest

open CheckingStackCountersWanted

/-- The single rule of the test machine: in state `0`, reading the letter `0` with the stack head
on the bottom marker and the counter at zero, move to state `1`, push `0`, increment the counter
and move the input head right. -/
def oneRule : Rule 1 1 2 1 where
  state := 0
  inputSymbol := .letter 0
  stackSymbol := .bottom
  zeroTests := fun _ => true
  nextState := 1
  stackInstruction := .push 0
  counterInstructions := fun _ => .pos
  inputMove := .pos

/-- The test machine: states `0` (initial) and `1` (final), reversal bound `0` and the single
rule `oneRule`. -/
def oneLetter : Machine 1 1 1 where
  states := 2
  initialState := 0
  finalStates := [1]
  reversalBound := 0
  rules := [oneRule]

/-- The configuration of `oneLetter` after its step on the word `[0]`. -/
def afterStep : Configuration 1 2 1 :=
  ⟨1, 2, ⟨[0], 1, false⟩, fun _ => ⟨1, .pos, 0⟩⟩

-- The rule of `oneLetter` applies to its initial configuration on the word `[0]`.
theorem step_initial : Step oneLetter [0] (initial oneLetter) afterStep := by
  refine ⟨oneRule, List.mem_singleton_self _, rfl, rfl, rfl, rfl, fun _ => rfl, rfl,
    le_rfl, ⟨⟨by simp [initial], by simp [initial]⟩, ⟨by simp [afterStep], by simp [afterStep]⟩,
      rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, le_rfl, le_rfl⟩⟩

-- `oneLetter` accepts the word `[0]`.
theorem accepts_oneLetter : Accepts oneLetter [0] :=
  ⟨afterStep, Relation.ReflTransGen.single step_initial, by decide⟩

-- `oneLetter` does not accept the empty word: no rule applies to its initial configuration, and
-- its initial state is not final.
theorem not_accepts_oneLetter_nil : ¬ Accepts oneLetter [] := by
  rintro ⟨c, hc, hfin⟩
  rcases hc.cases_head with rfl | ⟨c', ⟨r, hr, -, -, hin, -⟩, -⟩
  · exact absurd hfin (by decide)
  · rw [List.mem_singleton.mp hr] at hin
    simp [markedWord, initial, oneRule] at hin

-- `oneLetter` is one-way and deterministic.
theorem oneLetter_mem_DCSACM : oneLetter ∈ DCSACM 1 1 1 := by
  refine ⟨fun r hr => ?_, fun r hr s hs _ _ _ _ => ?_⟩
  · rw [List.mem_singleton.mp hr]
    decide
  · rw [List.mem_singleton.mp hr, List.mem_singleton.mp hs]

-- The model gives `oneLetter` the same acceptance on `[0]`.
example : checkingStackCounterAutomata.accepts oneLetter [0] :=
  (checkingStackCounterAutomata.accepts_spec _ _).mpr accepts_oneLetter

-- Membership of `[0]` for the machine `oneLetter` of the class `DCSACM 1 1 1` holds in the model.
example : checkingStackCounterAutomata.membership (DCSACM 1 1 1)
    ⟨oneLetter, oneLetter_mem_DCSACM⟩ [0] :=
  (checkingStackCounterAutomata.membership_spec _ _ _).mpr accepts_oneLetter

-- The empty word is not in the language of `oneLetter`.
example : [] ∉ checkingStackCounterAutomata.acceptedLanguage oneLetter := by
  rw [checkingStackCounterAutomata.language_spec]
  exact not_accepts_oneLetter_nil

-- A decrement after an increment is a reversal, legal with reversal bound `1`.
example : Counter.Step 1 ⟨1, .pos, 0⟩ .neg ⟨0, .neg, 1⟩ :=
  ⟨rfl, rfl, by decide, by decide, le_rfl⟩

-- With reversal bound `0`, a decrement after an increment has no successor.
example (c' : Counter) : ¬ Counter.Step 0 ⟨1, .pos, 0⟩ .neg c' := by
  rintro ⟨-, -, hrev, -, hle⟩
  rw [hrev] at hle
  exact absurd hle (by decide)

-- A stack in reading mode can no longer push.
example (t : Stack (Fin 1)) : ¬ Stack.Step ⟨[0], 1, true⟩ (.push 0) t := by
  rintro ⟨-, -, h, -⟩
  exact Bool.noConfusion h

-- A stack in writing mode may move its head down and so enter reading mode.
example : Stack.Step (⟨[0], 1, false⟩ : Stack (Fin 1)) (.read .neg) ⟨[0], 0, true⟩ :=
  ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, rfl, rfl, rfl⟩

end CheckingStackCountersTest
