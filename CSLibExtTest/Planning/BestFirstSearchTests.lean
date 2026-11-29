/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.BestFirstSearch
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.NormNum

/-! Semantic tests for bounded best-first search. All expected paths and budgets are hand-traced. -/

set_option autoImplicit false

open scoped NNReal

namespace Cslib.Planning.DeterministicSearch

private def terminal (goal : Bool) : Problem Unit where
  initial := ()
  Action _ := Empty
  step _ a := nomatch a
  goal _ := goal = true
  goalDecidable _ := inferInstance
  stepCost _ a := nomatch a

private def terminalActions (goal : Bool) (s : Unit) : List ((terminal goal).Action s) := []

private theorem terminalNodup (goal : Bool) (s : Unit) : (terminalActions goal s).Nodup :=
  List.nodup_nil

private theorem terminalCover (goal : Bool) (s : Unit) (a : (terminal goal).Action s) :
    a ∈ terminalActions goal s := nomatch a

private noncomputable def terminalSearch (goal : Bool) (fuel : Nat) :=
  bestFirst (terminal goal) (terminalActions goal) (terminalNodup goal) (terminalCover goal)
    (fun _ _ _ => (0 : Nat)) none fuel

-- Testing the root uses one removal, even though it has no applicable actions.
example : terminalSearch true 0 = none := by
  rw [terminalSearch, bestFirst_eq_replay]
  rfl

example : terminalSearch true 1 = some (some (.nil (), 0)) := by
  rw [terminalSearch, bestFirst_eq_replay]
  rfl

-- The last allowed removal can establish failure instead of exhaustion.
example : terminalSearch false 1 = some none := by
  rw [terminalSearch, bestFirst_eq_replay]
  rfl

-- `s` has arcs to `a` (cost 5) and `b` (cost 1), in that order. There are also arcs
-- `b → a` and `a → g`, each of cost 1. The priority `a < b < g` closes `a` early.
private inductive Vertex where
  | s | a | b | g
  deriving DecidableEq

private def diamondStep : Vertex → Bool → Vertex
  | .s, false => .a
  | .s, true => .b
  | .a, _ => .g
  | .b, _ => .a
  | .g, _ => .g

private def diamondCost : Vertex → Bool → ℝ≥0
  | .s, false => 5
  | _, _ => 1

-- The two labels at `a` and `b` lead to the same successor at the same cost.
private def diamond : Problem Vertex where
  initial := .s
  Action _ := Bool
  step := diamondStep
  goal v := v = .g
  goalDecidable _ := inferInstance
  stepCost := diamondCost

private def diamondActions (v : Vertex) : List (diamond.Action v) := [false, true]

private theorem diamondNodup (v : Vertex) : (diamondActions v).Nodup := by
  change ([false, true] : List Bool).Nodup
  decide

private theorem diamondCover (v : Vertex) (a : diamond.Action v) : a ∈ diamondActions v := by
  have h (b : Bool) : b ∈ ([false, true] : List Bool) := by
    cases b <;> decide
  exact h a

private def expensivePlan : diamond.Plan diamond.initial :=
  .cons false (.cons false (.nil Vertex.g))

private def cheapPlan : diamond.Plan diamond.initial :=
  .cons true (.cons false (.cons false (.nil Vertex.g)))

private def aFirst : Vertex → Nat
  | .s | .a => 0
  | .b => 1
  | .g => 2

private def bFirst : Vertex → Nat
  | .s | .b => 0
  | .a => 1
  | .g => 2

private noncomputable def diamondSearch (rank : Vertex → Nat) (mode : Option Bool) (fuel : Nat) :=
  bestFirst diamond diamondActions diamondNodup diamondCover (fun v _ _ => rank v) mode fuel

local macro "replay_diamond" : tactic => `(tactic|
  first
  | rfl
  | dsimp only [diamond, diamondActions]
    norm_num [aFirst, bFirst, diamondStep, diamondCost, expensivePlan, cheapPlan,
      List.foldlM, List.foldl, List.find?, List.filter, List.append, List.map, List.zipIdx,
      HAppend.hAppend, Append.append, Bind.bind, Pure.pure, Except.bind, Except.pure,
      throw, throwThe, MonadExceptOf.throw, List.drop, List.head?, List.eraseIdx, List.min?,
      min_def, Prod.Lex.toLex_le_toLex, Prod.Lex.le_iff]
    try rfl)

-- With all scores tied, `s, a, b` are removed before `g`, even though `g` is generated at `a`.
example : diamondSearch (fun _ => 0) none 3 = none := by
  rw [diamondSearch, bestFirst_eq_replay]
  replay_diamond

example : diamondSearch (fun _ => 0) none 4 = some (some (expensivePlan, 6)) := by
  rw [diamondSearch, bestFirst_eq_replay]
  replay_diamond

-- Without reopening, the removal order is `s, a, b, g` and the original path survives.
example : diamondSearch aFirst (some false) 4 = some (some (expensivePlan, 6)) := by
  rw [diamondSearch, bestFirst_eq_replay]
  replay_diamond

-- With reopening there is a second removal of `a`; the next goal removal returns the cheap path.
example : diamondSearch aFirst (some true) 4 = none := by
  rw [diamondSearch, bestFirst_eq_replay]
  replay_diamond

example : diamondSearch aFirst (some true) 5 = some (some (cheapPlan, 3)) := by
  rw [diamondSearch, bestFirst_eq_replay]
  replay_diamond

-- When `b` is chosen before `a`, the cheaper route to open `a` replaces the old one.
example : diamondSearch bFirst (some false) 4 = some (some (cheapPlan, 3)) := by
  rw [diamondSearch, bestFirst_eq_replay]
  replay_diamond

private def parallel : Problem Bool where
  initial := false
  Action b := if b then Empty else Bool
  step b _ := !b
  goal _ := False
  goalDecidable _ := inferInstance
  stepCost _ _ := 0

private def parallelActions : ∀ b, List (parallel.Action b)
  | false => [false, true]
  | true => []

private theorem parallelNodup (b : Bool) : (parallelActions b).Nodup := by
  cases b
  · exact (by decide : ([false, true] : List Bool).Nodup)
  · exact List.nodup_nil

private theorem parallelCover (b : Bool) (a : parallel.Action b) : a ∈ parallelActions b := by
  cases b with
  | false =>
    change (a : Bool) ∈ ([false, true] : List Bool)
    cases a <;> decide
  | true => nomatch a

private noncomputable def parallelSearch (mode : Option Bool) (fuel : Nat) :=
  bestFirst parallel parallelActions parallelNodup parallelCover (fun _ _ _ => (0 : Nat)) mode fuel

-- In graph mode, only one zero-cost arrival at `true` is removed; tree mode removes both.
example : parallelSearch (some true) 2 = some none := by
  rw [parallelSearch, bestFirst_eq_replay]
  dsimp only [parallel, parallelActions]
  norm_num [List.foldlM, List.foldl, List.find?, List.zipIdx,
    Bind.bind, Pure.pure, Except.bind, Except.pure, throw, throwThe, MonadExceptOf.throw,
    List.drop, List.head?, List.min?, min_def, Prod.Lex.toLex_le_toLex, Prod.Lex.le_iff]
  rfl

example : parallelSearch none 2 = none := by
  rw [parallelSearch, bestFirst_eq_replay]
  rfl

example : parallelSearch none 3 = some none := by
  rw [parallelSearch, bestFirst_eq_replay]
  rfl

-- A client can pass a score depending on path cost and consume the plan supplied on success.
example : (bestFirst diamond diamondActions diamondNodup diamondCover (fun _ _ cost => cost)
    (some false) 4).map (Option.map Prod.fst) = some (some cheapPlan) := by
  rw [bestFirst_eq_replay]
  replay_diamond

end Cslib.Planning.DeterministicSearch
