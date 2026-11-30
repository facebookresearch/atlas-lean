/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.SAT.BoundedWidthImplication
public meta import CSLibExt.Algorithms.SAT.BoundedWidthImplication

/-!
# Tests for bounded-width implication

The tests check the executable decision instances and a direct semantic argument for a
formula that needs two clauses to force a value when there is no partial assignment.
-/

open Cslib.Logic.LegacyPL

private def positiveClause : CNFClause := [(0, true), (1, true)]
private def negativeClause : CNFClause := [(0, true), (1, false)]
private def twoClauses : CNF := [positiveClause, negativeClause]
private def unset : ℕ → Option Bool := fun _ ↦ none
private def setY : ℕ → Option Bool := fun y ↦ if y = 1 then some false else none

-- Check all four assignments to the two relevant variables directly in the CNF semantics.
example (a b : Bool) : twoClauses.Satisfies (fun y ↦ if y = 0 then a else b) ↔ a = true := by
  cases a <;> cases b <;> simp [twoClauses, positiveClause, negativeClause]

-- Each clause has a model with x = false, though the pair of clauses does not.
example : positiveClause.Satisfies (fun y ↦ y == 1) := by
  simp [positiveClause]

example : negativeClause.Satisfies (fun _ ↦ false) := by
  simp [negativeClause]

#guard decide (twoClauses.SImplies 2 unset 0 true)
#guard decide (¬twoClauses.SImplies 1 unset 0 true)
#guard decide (twoClauses.SImplies 1 setY 0 true)
#guard decide (twoClauses.SImpliedValue 2 unset 0 true)

-- The decision procedure queries only finitely many values, even for an infinite-support τ.
#guard decide (twoClauses.SImplies 1 (fun y ↦ if y = 0 then none else some false) 0 true)

-- Positive s is required, and an already assigned variable is not a target.
#guard decide (¬CNF.SImplies [[(0, true)]] 0 unset 0 true)
#guard decide (¬CNF.SImplies [[]] 1 (fun _ ↦ some true) 0 true)

-- An empty formula has no witness, whereas an empty clause forces both polarities.
#guard decide (¬CNF.SImplies [] 1 unset 0 true)
#guard decide (CNF.SImplies [[]] 1 unset 0 true ∧ CNF.SImplies [[]] 1 unset 0 false)
#guard decide (¬CNF.SImpliedValue [[]] 1 unset 0 true ∧ ¬CNF.SImpliedValue [[]] 1 unset 0 false)

-- Two different witnesses (each individually satisfiable) can also force opposite values.
#guard decide (CNF.SImplies [[(0, true)], [(0, false)]] 1 unset 0 true ∧
  CNF.SImplies [[(0, true)], [(0, false)]] 1 unset 0 false)
#guard decide (¬CNF.SImpliedValue [[(0, true)], [(0, false)]] 1 unset 0 true)

-- A duplicate clause does not turn a one-clause failure into a two-clause success.
#guard decide (¬CNF.SImplies [positiveClause, positiveClause] 2 unset 0 true)

-- A semantic client: an implied value supplies a bound and a forcing set.
example (h : twoClauses.SImpliedValue 2 unset 0 true) (v : ℕ → Bool)
    (hv : twoClauses.Satisfies v) : v 0 = true := by
  obtain ⟨_, _, ψ, hsub, _, hforce⟩ := h.1
  exact hforce v (by simp [unset]) fun c hc ↦ CNF.satisfies_def.mp hv c
    (List.mem_toFinset.mp (hsub hc))
