/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.StaticSingleAssignment
import Mathlib.Tactic.FinCases

/-!
# Tests for static single assignment form

A two-block control-flow graph has two ordinary definitions at its entry and two φ-functions at a
loop header. On the back edge the φ-functions swap their two targets. The test checks that the
program has exactly one definition of every static variable and that the swap reads both operands
from the pre-state, rather than updating them sequentially.
-/

namespace Cslib.StaticAnalysis.SSA.Tests

/-- The entry reaches a loop header, which has a back edge to itself. -/
def swapGraph : Digraph Bool := ⟨fun _ target => target = true⟩

/-- The first φ-function keeps the first entry value on entry and reads the second φ-target on the
back edge. -/
def firstSource (predecessor : Bool) : Fin 4 := if predecessor then 3 else 0

/-- The second φ-function keeps the second entry value on entry and reads the first φ-target on the
back edge. -/
def secondSource (predecessor : Bool) : Fin 4 := if predecessor then 2 else 1

/-- A small SSA program with two ordinary definitions and two φ-definitions. -/
def swapProgram : Program Bool Bool (Fin 4) where
  graph := swapGraph
  entry := false
  reachable block := by
    cases block
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single rfl
  sourceName staticVar := staticVar = 1 ∨ staticVar = 3
  definitions block := if block then
    [{ target := 2, kind := .phi firstSource }, { target := 3, kind := .phi secondSource }]
  else
    [{ target := 0, kind := .ordinary }, { target := 1, kind := .ordinary }]
  uses block := if block then [2, 3] else []

/-- Each of the four static variables has exactly one definition occurrence. -/
example : swapProgram.IsSSA := by
  constructor
  · rintro ⟨block, index⟩ ⟨block', index'⟩ h
    cases block <;> cases block' <;> fin_cases index <;> fin_cases index' <;>
      simp_all [Program.Definition.staticVar, Program.Definition.data, swapProgram]
  · intro staticVar
    fin_cases staticVar
    · exact ⟨⟨false, ⟨0, by simp [swapProgram]⟩⟩, rfl⟩
    · exact ⟨⟨false, ⟨1, by simp [swapProgram]⟩⟩, rfl⟩
    · exact ⟨⟨true, ⟨0, by simp [swapProgram]⟩⟩, rfl⟩
    · exact ⟨⟨true, ⟨1, by simp [swapProgram]⟩⟩, rfl⟩

/-- Values before the loop back edge. -/
def before (staticVar : Fin 4) : Nat :=
  if staticVar = 0 then 10 else if staticVar = 1 then 20 else if staticVar = 2 then 1 else 2

/-- Both φ-targets are swapped from the same pre-state. -/
def after (staticVar : Fin 4) : Nat :=
  if staticVar = 0 then 10 else if staticVar = 1 then 20 else if staticVar = 2 then 2 else 1

/-- The φ-functions swap in parallel: the first target gets the old second target, and vice versa. -/
example : swapProgram.ParallelPhiStep true true before after := by
  constructor
  · rfl
  constructor
  · rintro ⟨block, index⟩ source hblock hkind
    simp only [Program.Definition.block] at hblock
    subst block
    fin_cases index
    · change DefinitionKind.phi firstSource = DefinitionKind.phi source at hkind
      injection hkind with hsource
      subst source
      simp [Program.Definition.staticVar, Program.Definition.data, swapProgram, firstSource,
        before, after]
    · change DefinitionKind.phi secondSource = DefinitionKind.phi source at hkind
      injection hkind with hsource
      subst source
      simp [Program.Definition.staticVar, Program.Definition.data, swapProgram, secondSource,
        before, after]
  · intro staticVar hnotTarget
    fin_cases staticVar
    · rfl
    · rfl
    · exfalso
      apply hnotTarget
      exact ⟨⟨true, ⟨0, by simp [swapProgram]⟩⟩, firstSource, rfl, rfl, rfl⟩
    · exfalso
      apply hnotTarget
      exact ⟨⟨true, ⟨1, by simp [swapProgram]⟩⟩, secondSource, rfl, rfl, rfl⟩

end Cslib.StaticAnalysis.SSA.Tests
