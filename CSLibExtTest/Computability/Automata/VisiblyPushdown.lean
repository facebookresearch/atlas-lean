/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.VisiblyPushdown

/-! # Tests for visible stack operations and acceptance -/

namespace Cslib.Automata.VisiblyPushdown

private def testKind (a : Fin 3) : Action :=
  if a = 0 then .call else if a = 1 then .ret else .internal

private def oddLengthDFA : DFA (Fin 3) Bool where
  step q _ := !q
  start := false
  accept := {true}

-- Exercise the converted machine itself: a bottom return, a call, then a local step.
-- The accepting configuration still has the symbol pushed by the call.
example : ([1, 0, 2] : List (Fin 3)) ∈ (VPA.ofDFA testKind oddLengthDFA).language := by
  classical
  apply VPA.mem_language_iff.mpr
  refine ⟨false, Finset.mem_singleton_self _, true, ?_, [()], ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  · exact .stepL (.bottom (by decide) (Finset.mem_singleton_self _))
      (.stepL (.push (by decide) (Finset.mem_singleton_self _))
        (.stepL (.internal (by decide) (Finset.mem_singleton_self _)) .refl))

-- The bottom return and the call are both possible, but the DFA ends in its rejecting state.
example : ([1, 0] : List (Fin 3)) ∉ (VPA.ofDFA testKind oddLengthDFA).language := by
  rw [VPA.language_ofDFA]
  change ¬(oddLengthDFA.eval [1, 0] = true)
  decide +kernel

private def testVPA : VPA testKind Bool Unit where
  finiteAlphabet := inferInstance
  finiteStates := inferInstance
  finiteStackAlphabet := inferInstance
  initial := {false}
  final := {true}
  push q _ := if q then ∅ else {(true, ())}
  pop q _ top := if top.isNone then {q} else ∅
  localStep q _ := {q}

private theorem readBottom : testVPA.Step (false, []) 1 (false, []) :=
  .bottom (by decide) (by decide +kernel)

private theorem pushUnit : testVPA.Step (false, []) 0 (true, [()]) :=
  .push (by decide) (by decide +kernel)

private theorem takeLocal : testVPA.Step (true, [()]) 2 (true, [()]) :=
  .internal (by decide) (by decide +kernel)

-- Two bottom returns leave the marker usable. The final state accepts with one symbol above it.
example : ([1, 1, 0, 2] : List (Fin 3)) ∈ testVPA.language :=
  VPA.mem_language_iff.mpr ⟨false, by decide +kernel, true, by decide +kernel, [()],
    .stepL readBottom (.stepL readBottom (.stepL pushUnit (.stepL takeLocal .refl)))⟩

example : ([1, 1, 0, 2] : List (Fin 3)) ∈ testVPA.toPDA.accepts := by
  rw [VPA.toPDA_accepts]
  exact VPA.mem_language_iff.mpr ⟨false, by decide +kernel, true, by decide +kernel, [()],
    .stepL readBottom (.stepL readBottom (.stepL pushUnit (.stepL takeLocal .refl)))⟩

-- Although the push table is nonempty at letter 2, a local letter may not take that transition.
example : ¬testVPA.Step (false, []) 2 (true, [()]) := by
  intro h
  cases h with
  | push hrole _ => exact (by decide : testKind 2 ≠ .call) hrole

-- The bottom return cannot be applied when an ordinary symbol is on top.
example : ¬testVPA.Step (true, [()]) 1 (true, []) := by
  intro h
  cases h with
  | pop _ ht => exact (by decide : true ∉ testVPA.pop true 1 (some ())) ht

-- The call leaves an ordinary symbol, so the bottom table cannot accept the remaining return.
private theorem rejectReturnAboveBottom : ([0, 1] : List (Fin 3)) ∉ testVPA.language := by
  rw [VPA.mem_language_iff]
  rintro ⟨q, hq, r, hr, s, h⟩
  have hq' : q = false := by simpa [testVPA] using hq
  subst q
  cases h with
  | stepL h₁ h₂ =>
    cases h₁ with
    | push _ _ =>
      cases h₂ with
      | stepL h₃ _ =>
        cases h₃ with
        | pop _ ht => simp [testVPA] at ht
        | push hk _ => exact (by decide : testKind 1 ≠ .call) hk
        | internal hk _ => exact (by decide : testKind 1 ≠ .internal) hk
    | bottom hk _ => exact (by decide : testKind 0 ≠ .ret) hk
    | internal hk _ => exact (by decide : testKind 0 ≠ .internal) hk

-- Entering the PDA's drain phase cannot discard the unread return either.
example : ([0, 1] : List (Fin 3)) ∉ testVPA.toPDA.accepts := by
  rw [VPA.toPDA_accepts]
  exact rejectReturnAboveBottom

example : [false, false, true, true] ∈ matchedBlockVPA.language := by
  rw [matchedBlockVPA_language]
  exact ⟨2, rfl⟩

example : [false, false, true] ∉ matchedBlockVPA.language := by
  rw [matchedBlockVPA_language]
  rintro ⟨n, h⟩
  have hlen := congrArg List.length h
  simp at hlen
  omega

example : [true, false] ∉ matchedBlockVPA.language := by
  rw [matchedBlockVPA_language]
  rintro ⟨n, h⟩
  have hlen := congrArg List.length h
  simp at hlen
  have hn : n = 1 := by omega
  subst n
  cases h

example : [true, false, true, false] ∈ equalLetterCounts := by
  change ([true, false, true, false] : List Bool).count false =
    [true, false, true, false].count true
  decide +kernel

end Cslib.Automata.VisiblyPushdown
