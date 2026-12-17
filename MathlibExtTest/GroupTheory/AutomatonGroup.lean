/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AutomatonGroup

/-!
# Tests for invertible Mealy automata

The binary adding machine tests the direction of the state action and its inverse, its tree
sections, and the finitely generated group API through an ordinary module import.
-/

namespace MathlibExtTest.GroupTheory.AutomatonGroup

open MathlibExt.GroupTheory
open MathlibExt.GroupTheory.FiniteStateTree

/-- Add one to a binary word, reading least significant digit first. State `0` carries;
state `1` copies the remaining digits. -/
private def carryAutomaton : InvertibleMealy 2 2 where
  next p x := if p = 0 ∧ x = 1 then 0 else 1
  output p := if p = 0 then Equiv.swap 0 1 else 1

-- The carry follows the input digit, not the flipped output digit.
example : carryAutomaton.statePerm 0 [1, 1, 0] = [0, 0, 1] := by
  simp [carryAutomaton]

-- The inverse chooses its transition using the recovered input letter.
example : (carryAutomaton.statePerm 0).symm [0, 0, 1] = [1, 1, 0] := by
  simp [carryAutomaton]

-- Traversing a prefix that resolves the carry makes the section copy the suffix.
example : treeSection (carryAutomaton.statePerm 0) [1, 0] [1, 0] = [1, 0] := by
  rw [carryAutomaton.treeSection_statePerm]
  simp [carryAutomaton]

-- In contrast, traversing two ones leaves the carry pending.
example : treeSection (carryAutomaton.statePerm 0) [1, 1] [1, 0] = [0, 1] := by
  rw [carryAutomaton.treeSection_statePerm]
  simp [carryAutomaton]

-- The subgroup includes composites of state actions, not just the state actions themselves.
example : (carryAutomaton.statePerm 0) ^ 2 ∈ carryAutomaton.group ∧
    ((carryAutomaton.statePerm 0) ^ 2) [0, 0] = [0, 1] := by
  refine ⟨pow_mem (carryAutomaton.statePerm_mem_group 0) 2, ?_⟩
  rw [pow_two, Equiv.Perm.mul_apply]
  simp [carryAutomaton]

-- An importing module can construct the abstract predicate using the generated group's identity.
example : IsAutomatonGroup carryAutomaton.group :=
  ⟨2, 2, carryAutomaton, ⟨MulEquiv.refl _⟩⟩

-- The definitions and finiteness instances are available through a normal module import.
example (p : Fin 2) : carryAutomaton.reached p [] = p := rfl

example (p : Fin 2) (w : List (Fin 2)) : carryAutomaton.statePerm p w = carryAutomaton.run p w :=
  rfl

example (p : Fin 2) (w : List (Fin 2)) :
    (carryAutomaton.statePerm p).symm w = carryAutomaton.decode p w := rfl

example : carryAutomaton.group.FG :=
  (Subgroup.fg_iff _).2 ⟨Set.range carryAutomaton.statePerm, rfl, Set.finite_range _⟩

example : Group.FG carryAutomaton.group := inferInstance

end MathlibExtTest.GroupTheory.AutomatonGroup
