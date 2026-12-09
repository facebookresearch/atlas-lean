/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.NA.BuchiMichel

open Cslib Cslib.Automata Cslib.Automata.NA.Buchi ωAcceptor ωSequence
open Cslib.Automata.NA.Buchi.Michel

example : Fintype.card (State 1) = 3 := card_state 1
example : Fintype.card (State 2) = 4 := card_state 2

example : permutationBlock (Equiv.refl (Fin 1)) = [some 0, none] := by decide

example : permutationWord (Equiv.refl (Fin 1)) ∉ language (automaton 1) :=
  permutationWord_not_mem _

example : permutationBlock (Equiv.swap (0 : Fin 2) 1) = [some 1, some 0, none] := by decide

example : permutationWord (Equiv.refl (Fin 2)) ∉ language (automaton 2) :=
  permutationWord_not_mem _

example : permutationWord (Equiv.swap (0 : Fin 2) 1) ∉ language (automaton 2) :=
  permutationWord_not_mem _

-- A leading delimiter does not prevent acceptance of the recurring edge 0 → 0.
example : [none, some (0 : Fin 1)] ++ω (const [some 0, some 0]).flatten ∈ language (automaton 1) := by
  apply lasso_mem_language (s₀ := .hold 0) (s := .hub)
  · simp [automaton]
  · simp [automaton]
  · refine .stepL (s2 := .hold 0) ?_ (.stepL ?_ .refl) <;> rfl
  · simp
  · refine .stepL (s2 := .hold 0) ?_ (.stepL ?_ .refl) <;> rfl

-- A direct run through the accepting hub on both edges 0 → 1 and 1 → 0.
example : [some (0 : Fin 2)] ++ω (const [some 1, none, some 1, some 0, none, some 0]).flatten ∈
    language (automaton 2) := by
  apply lasso_mem_language (s₀ := .hold 0) (s := .hub)
  · simp [automaton]
  · simp [automaton]
  · refine .stepL ?_ .refl
    rfl
  · simp
  · refine .stepL (s2 := .hold 1) ?_ (.stepL (s2 := .hold 1) ?_
      (.stepL (s2 := .hub) ?_ (.stepL (s2 := .hold 0) ?_
        (.stepL (s2 := .hold 0) ?_ (.stepL ?_ .refl))))) <;> rfl
