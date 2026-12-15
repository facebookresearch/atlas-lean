/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.StringMatching.PatternContainment

/-! # Tests for minimal pattern-containment automata -/

open Cslib.Algorithms.Lean.StringMatching

-- A third zero must retain the overlapping two-letter prefix. The following letters after
-- the match must not undo acceptance, even though the pattern is no longer a suffix.
example : (containmentDFA [false, false, true, false]).eval
    [false, false, false, true, false, true, true] = Fin.last 4 := by decide

-- These symbols occur in order, but not as a contiguous copy of the pattern.
example : [true, true, false, false, true] ∈ (containmentDFA [true, false, true])ᶜ.accepts := by
  rw [DFA.accepts_compl, accepts_containmentDFA]
  change ¬ [true, false, true] <:+: [true, true, false, false, true]
  decide

example {α : Type*} [DecidableEq α] : (containmentDFA ([] : List α)).accepts = ⊤ := by
  rw [accepts_containmentDFA]
  ext w
  exact ⟨fun _ => trivial, fun _ => List.nil_infix⟩

example {α : Type*} [DecidableEq α] : (containmentDFA ([] : List α))ᶜ.accepts = ⊥ := by
  rw [DFA.accepts_compl, accepts_containmentDFA]
  ext w
  exact ⟨fun h => (h List.nil_infix).elim, False.elim⟩

-- Both source patterns, and independently a unary alphabet with arbitrary pattern length.
example : IsLeast {n : ℕ | ∃ M : DFA Bool (Fin n),
    M.accepts = {w | [false, true, true, false] <:+: w}} 5 :=
  isLeast_stateCount_containment _

example : IsLeast {n : ℕ | ∃ M : DFA Bool (Fin n),
    M.accepts = ({w | [false, true, false] <:+: w} : Language Bool)ᶜ} 4 :=
  isLeast_stateCount_avoidance _

example (k : ℕ) : IsLeast {n : ℕ | ∃ M : DFA Unit (Fin n),
    M.accepts = {w | List.replicate k () <:+: w}} (k + 1) := by
  simpa using isLeast_stateCount_containment (List.replicate k ())

-- An empty alphabet still needs a start state.
example : IsLeast {n : ℕ | ∃ M : DFA Empty (Fin n),
    M.accepts = ({w | ([] : List Empty) <:+: w} : Language Empty)ᶜ} 1 :=
  isLeast_stateCount_avoidance []

#print axioms Cslib.Algorithms.Lean.StringMatching.accepts_containmentDFA
#print axioms Cslib.Algorithms.Lean.StringMatching.isLeast_stateCount_containment
#print axioms Cslib.Algorithms.Lean.StringMatching.isLeast_stateCount_avoidance
