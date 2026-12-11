/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logic.DPLLFuelSuffices

/-!
# Tests for fuel sufficiency of deterministic DPLL search

This module exercises
`Cslib.Algorithms.SAT.DPLL.FuelSufficesWanted.fuel_suffices` on small concrete
formulas: a unit-propagation step, both split polarities (including a false
split evaluated after its true split returns false), the zero-fuel answers, a
depth bound, and the variable-count decrease along an evaluated edge.
-/

namespace CSLibExtTest.Logic.DPLLFuelSuffices

open Cslib.Logic.LegacyPL
open Cslib.Algorithms.SAT.DPLL
open Cslib.Algorithms.SAT.DPLL.FuelSufficesWanted

/-- A two-variable formula with a unit clause. -/
private def unitInput : CNF := [[(0, true)], [(0, false), (1, true)]]

/-- An unsatisfiable two-variable formula with no unit clause, whose true split
on variable `0` returns false. -/
private def splitInput : CNF :=
  [[(0, true), (1, true)], [(0, false), (1, true)], [(0, true), (1, false)],
    [(0, false), (1, false)]]

/-- The root call of the unit example, with fuel `1 + 1`. -/
private theorem unitRoot : CallAtDepth unitInput 0 (1 + 1) unitInput := by
  have hcard : unitInput.vars.card = 2 := by decide
  have h := (fuel_suffices unitInput).2.1
  rw [hcard] at h
  exact h

/-- The root call of the split example, with fuel `1 + 1`. -/
private theorem splitRoot : CallAtDepth splitInput 0 (1 + 1) splitInput := by
  have hcard : splitInput.vars.card = 2 := by decide
  have h := (fuel_suffices splitInput).2.1
  rw [hcard] at h
  exact h

example : dpll unitInput = decideWithFuel unitInput.vars.card unitInput :=
  (fuel_suffices unitInput).1

example : dpll unitInput = true := by decide

example : dpll splitInput = false := by decide

example : unitInput.vars.card = 2 := by decide

example : splitInput.vars.card = 2 := by decide

example : RecursiveChoice 1 unitInput (0, true) := by unfold RecursiveChoice; decide

example : RecursiveChoice 1 splitInput (0, true) := by unfold RecursiveChoice; decide

example : RecursiveChoice 1 splitInput (0, false) := by unfold RecursiveChoice; decide

example : (CNF.restrict (0, true) splitInput).vars.card < splitInput.vars.card := by
  have hchoice : RecursiveChoice 1 splitInput (0, true) := by unfold RecursiveChoice; decide
  exact ((fuel_suffices splitInput).2.2.2 0 1 splitInput (0, true) splitRoot hchoice).2.1

example : CallAtDepth splitInput 1 1 (CNF.restrict (0, true) splitInput) := by
  have hchoice : RecursiveChoice 1 splitInput (0, true) := by unfold RecursiveChoice; decide
  exact ((fuel_suffices splitInput).2.2.2 0 1 splitInput (0, true) splitRoot hchoice).2.2.2

example : (CNF.restrict (0, false) splitInput).vars.card < splitInput.vars.card := by
  have hchoice : RecursiveChoice 1 splitInput (0, false) := by unfold RecursiveChoice; decide
  exact ((fuel_suffices splitInput).2.2.2 0 1 splitInput (0, false) splitRoot hchoice).2.1

example : CallAtDepth splitInput 1 1 (CNF.restrict (0, false) splitInput) := by
  have hchoice : RecursiveChoice 1 splitInput (0, false) := by unfold RecursiveChoice; decide
  exact ((fuel_suffices splitInput).2.2.2 0 1 splitInput (0, false) splitRoot hchoice).2.2.2

example : CallAtDepth unitInput 1 1 (CNF.restrict (0, true) unitInput) := by
  have hchoice : RecursiveChoice 1 unitInput (0, true) := by unfold RecursiveChoice; decide
  exact ((fuel_suffices unitInput).2.2.2 0 1 unitInput (0, true) unitRoot hchoice).2.2.2

example : (CNF.restrict (0, true) unitInput).vars.card < unitInput.vars.card := by
  have hchoice : RecursiveChoice 1 unitInput (0, true) := by unfold RecursiveChoice; decide
  exact ((fuel_suffices unitInput).2.2.2 0 1 unitInput (0, true) unitRoot hchoice).2.1

example : ∀ (depth fuel : Nat) (formula : CNF),
    CallAtDepth unitInput depth fuel formula → depth ≤ 2 := by
  intro depth fuel formula hcall
  have h := (fuel_suffices unitInput).2.2.1 depth fuel formula hcall
  have hcard : unitInput.vars.card = 2 := by decide
  rw [hcard] at h
  exact h.1

/-- The call after the true split on `splitInput`, at depth 1 with fuel 1. -/
private theorem splitMid :
    CallAtDepth splitInput 1 1 (CNF.restrict (0, true) splitInput) := by
  have hchoice : RecursiveChoice 1 splitInput (0, true) := by unfold RecursiveChoice; decide
  exact ((fuel_suffices splitInput).2.2.2 0 1 splitInput (0, true) splitRoot hchoice).2.2.2

/-- The call after the true split then the unit `(1, true)` on `splitInput`,
at depth 2 with fuel 0. -/
private theorem splitDeep :
    CallAtDepth splitInput 2 0
      (CNF.restrict (1, true) (CNF.restrict (0, true) splitInput)) := by
  have hchoice : RecursiveChoice 0 (CNF.restrict (0, true) splitInput) (1, true) := by
    unfold RecursiveChoice
    decide
  exact ((fuel_suffices splitInput).2.2.2 1 0 _ (1, true) splitMid hchoice).2.2.2

example : (CNF.restrict (1, true) (CNF.restrict (0, true) splitInput)) = [[]] := by
  decide

example : decideWithFuel 0
    (CNF.restrict (1, true) (CNF.restrict (0, true) splitInput)) = false := by
  have hfacts := (fuel_suffices splitInput).2.2.1 2 0 _ splitDeep
  have hiff := (hfacts.2.2.2.2 rfl).2.2.1
  have hmem : ([] : CNFClause) ∈
      (CNF.restrict (1, true) (CNF.restrict (0, true) splitInput)) := by
    decide
  exact hiff.mpr hmem

example : decideWithFuel 0
    (CNF.restrict (1, true) (CNF.restrict (0, true) splitInput)) =
    decideWithFuel 1 (CNF.restrict (1, true) (CNF.restrict (0, true) splitInput)) := by
  have hfacts := (fuel_suffices splitInput).2.2.1 2 0 _ splitDeep
  have hagree := (hfacts.2.2.2.2 rfl).2.2.2 0
  simpa using hagree

/-- The call after one unit step on `unitInput`, at depth 1 with fuel 1. -/
private theorem unitMid :
    CallAtDepth unitInput 1 1 (CNF.restrict (0, true) unitInput) := by
  have hchoice : RecursiveChoice 1 unitInput (0, true) := by unfold RecursiveChoice; decide
  exact ((fuel_suffices unitInput).2.2.2 0 1 unitInput (0, true) unitRoot hchoice).2.2.2

/-- The call after two unit steps on `unitInput`, at depth 2 with fuel 0. -/
private theorem unitDeep :
    CallAtDepth unitInput 2 0
      (CNF.restrict (1, true) (CNF.restrict (0, true) unitInput)) := by
  have hchoice : RecursiveChoice 0 (CNF.restrict (0, true) unitInput) (1, true) := by
    unfold RecursiveChoice
    decide
  exact ((fuel_suffices unitInput).2.2.2 1 0 _ (1, true) unitMid hchoice).2.2.2

example : ∀ clause ∈ (CNF.restrict (1, true) (CNF.restrict (0, true) unitInput)),
    clause = [] := by
  have hfacts := (fuel_suffices unitInput).2.2.1 2 0 _ unitDeep
  exact (hfacts.2.2.2.2 rfl).1

example : decideWithFuel 0
    (CNF.restrict (1, true) (CNF.restrict (0, true) unitInput)) = true := by
  have hfacts := (fuel_suffices unitInput).2.2.1 2 0 _ unitDeep
  have hiff := (hfacts.2.2.2.2 rfl).2.1
  have heq : (CNF.restrict (1, true) (CNF.restrict (0, true) unitInput)) = [] := by
    decide
  exact hiff.mpr heq

end CSLibExtTest.Logic.DPLLFuelSuffices
