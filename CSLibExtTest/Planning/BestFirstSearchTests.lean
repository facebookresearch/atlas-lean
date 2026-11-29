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

private def terminal (goal : Bool) : Problem Unit :=
  Problem.mk () (fun _ => Empty) (fun _ a => nomatch a) (fun _ => goal = true)
    (fun _ => inferInstance) (fun _ a => nomatch a)

private def terminalActions (goal : Bool) (s : Unit) : List ((terminal goal).Action s) := []

private theorem terminalNodup (goal : Bool) (s : Unit) : (terminalActions goal s).Nodup :=
  List.nodup_nil

private theorem terminalCover (goal : Bool) (s : Unit) (a : (terminal goal).Action s) :
    a ∈ terminalActions goal s := by
  dsimp only [terminal, Problem.action_mk] at a
  exact a.elim

private noncomputable def terminalSearch (goal : Bool) (fuel : Nat) :=
  bestFirst (terminal goal) (terminalActions goal) (terminalNodup goal) (terminalCover goal)
    (fun _ _ _ => (0 : Nat)) none fuel

-- Testing the root uses one removal, even though it has no applicable actions.
example : terminalSearch true 0 = none := by
  rw [terminalSearch, bestFirst_eq_replay]
  dsimp only [terminal, Problem.initial_mk]
  rfl

example : terminalSearch true 1 = some (some (.nil (), 0)) := by
  rw [terminalSearch, bestFirst_eq_replay]
  dsimp only [terminal, Problem.initial_mk, Problem.goal_mk, Problem.goalDecidable_mk]
  rfl

-- The last allowed removal can establish failure instead of exhaustion.
example : terminalSearch false 1 = some none := by
  rw [terminalSearch, bestFirst_eq_replay]
  dsimp only [terminal, terminalActions, Problem.initial_mk, Problem.goal_mk,
    Problem.goalDecidable_mk]
  rfl

private inductive Vertex where
  | s | a | b | g
  deriving DecidableEq

-- Every vertex has the two labels `false` and `true` in these fixtures.
private def boolActions (start : Vertex) (step : Vertex → Bool → Vertex) (goal : Vertex → Prop)
    (decGoal : DecidablePred goal) (cost : Vertex → Bool → ℝ≥0) (v : Vertex) :
    List ((Problem.mk start (fun _ => Bool) step goal decGoal cost).Action v) := by
  dsimp only [Problem.action_mk]
  exact [false, true]

private theorem boolActions_nodup (start : Vertex) (step : Vertex → Bool → Vertex)
    (goal : Vertex → Prop) (decGoal : DecidablePred goal) (cost : Vertex → Bool → ℝ≥0)
    (v : Vertex) : (boolActions start step goal decGoal cost v).Nodup := by
  dsimp only [boolActions, Problem.action_mk, id]
  decide

private theorem boolActions_cover (start : Vertex) (step : Vertex → Bool → Vertex)
    (goal : Vertex → Prop) (decGoal : DecidablePred goal) (cost : Vertex → Bool → ℝ≥0)
    (v : Vertex) (a : (Problem.mk start (fun _ => Bool) step goal decGoal cost).Action v) :
    a ∈ boolActions start step goal decGoal cost v := by
  dsimp (config := { instances := true }) only [boolActions, Problem.action_mk, id] at a ⊢
  cases a <;> decide

-- `s` has arcs to `a` (cost 5) and `b` (cost 1), in that order. There are also arcs
-- `b → a` and `a → g`, each of cost 1. The priority `a < b < g` closes `a` early.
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
private def diamond : Problem Vertex :=
  Problem.mk .s (fun _ => Bool) diamondStep (· = .g) (fun _ => inferInstance) diamondCost

private def diamondActions (v : Vertex) : List (diamond.Action v) := by
  unfold diamond
  exact boolActions .s diamondStep (· = .g) (fun _ => inferInstance) diamondCost v

private theorem diamondNodup (v : Vertex) : (diamondActions v).Nodup := by
  unfold diamondActions
  exact boolActions_nodup ..

private theorem diamondCover (v : Vertex) (a : diamond.Action v) : a ∈ diamondActions v := by
  unfold diamondActions diamond at *
  exact boolActions_cover ..

local macro "diamond_fields" : tactic => `(tactic|
  dsimp only [diamond, diamondActions, boolActions,
    Problem.initial_mk, Problem.action_mk, Problem.step_mk, Problem.goal_mk,
    Problem.goalDecidable_mk, Problem.stepCost_mk, id])

private def expensivePlan : diamond.Plan diamond.initial := by
  diamond_fields
  refine Problem.Plan.cons (s := Vertex.s) ?_ ?_
  · diamond_fields
    exact false
  · dsimp only [Problem.step_mk, diamondStep]
    refine Problem.Plan.cons (s := Vertex.a) ?_ ?_
    · diamond_fields
      exact false
    · dsimp only [Problem.step_mk, diamondStep]
      exact .nil Vertex.g

private def cheapPlan : diamond.Plan diamond.initial := by
  diamond_fields
  refine Problem.Plan.cons (s := Vertex.s) ?_ ?_
  · diamond_fields
    exact true
  · dsimp only [Problem.step_mk, diamondStep]
    refine Problem.Plan.cons (s := Vertex.b) ?_ ?_
    · diamond_fields
      exact false
    · dsimp only [Problem.step_mk, diamondStep]
      refine Problem.Plan.cons (s := Vertex.a) ?_ ?_
      · diamond_fields
        exact false
      · dsimp only [Problem.step_mk, diamondStep]
        exact .nil Vertex.g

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

local macro "normalize_frontier" : tactic => `(tactic|
  norm_num [aFirst, bFirst, diamondStep, diamondCost, expensivePlan, cheapPlan,
    List.foldlM, List.foldl, List.find?, List.filter, List.append, List.map, List.zipIdx,
    HAppend.hAppend, Append.append, Bind.bind, Pure.pure, Except.bind, Except.pure,
    throw, throwThe, MonadExceptOf.throw, List.drop, List.head?, List.eraseIdx, List.min?,
    min_def, Prod.Lex.toLex_le_toLex, Prod.Lex.le_iff])

local macro "replay_diamond" : tactic => `(tactic|
  first
  | diamond_fields
    first | rfl | (normalize_frontier; try rfl))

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

-- A client can pass a score depending on path cost and consume the plan supplied on success.
example : (bestFirst diamond diamondActions diamondNodup diamondCover (fun _ _ cost => cost)
    (some false) 4).map (Option.map Prod.fst) = some (some cheapPlan) := by
  rw [bestFirst_eq_replay]
  replay_diamond

private def tiedGoalStep : Vertex → Bool → Vertex
  | .s, false => .a
  | .s, true => .b
  | .b, false => .g
  | .b, true => .a
  | .a, _ => .a
  | .g, _ => .g

private def tiedGoalCost (direct : ℝ≥0) : Vertex → Bool → ℝ≥0
  | .s, false => direct
  | .b, false => 3
  | _, _ => 1

private def tiedGoalFlag : Vertex → Bool
  | .a | .g => true
  | .s | .b => false

private abbrev tiedGoal : Vertex → Prop := fun v => tiedGoalFlag v = true
private abbrev tiedGoalDecidable : DecidablePred tiedGoal := fun _ => inferInstance

private theorem tiedGoal_a : tiedGoal .a := by decide
private theorem tiedGoal_g : tiedGoal .g := by decide
private theorem not_tiedGoal_s : ¬ tiedGoal .s := by decide
private theorem not_tiedGoal_b : ¬ tiedGoal .b := by decide

private abbrev tiedGoalProblem (direct : ℝ≥0) : Problem Vertex :=
  Problem.mk .s (fun _ => Bool) tiedGoalStep tiedGoal tiedGoalDecidable (tiedGoalCost direct)

private noncomputable def tiedGoalRank (favorCheaper : Bool) (v : Vertex) (cost : ℝ≥0) : Nat :=
  match v with
  | .s | .b => 0
  | .a => if favorCheaper = true ∧ cost < 3 then 1 else 2
  | .g => 2

private noncomputable def tiedGoalSearch (direct : ℝ≥0) (mode : Option Bool := some false)
    (favorCheaper : Bool := false) : Option (Option ℝ≥0) := by
  let p := tiedGoalProblem direct
  let enumerates := boolActions Vertex.s tiedGoalStep tiedGoal tiedGoalDecidable (tiedGoalCost direct)
  let nodup := boolActions_nodup Vertex.s tiedGoalStep tiedGoal tiedGoalDecidable (tiedGoalCost direct)
  let cover := boolActions_cover Vertex.s tiedGoalStep tiedGoal tiedGoalDecidable (tiedGoalCost direct)
  exact (bestFirst p enumerates nodup cover (fun v _ cost => tiedGoalRank favorCheaper v cost)
    mode 3).map (Option.map Prod.snd)

local macro "replay_tied_goals" : tactic => `(tactic|
  first
  | unfold tiedGoalSearch tiedGoalProblem
    dsimp only
    rw [bestFirst_eq_replay]
    dsimp only [boolActions,
      Problem.initial_mk, Problem.action_mk, Problem.step_mk, Problem.goal_mk,
      Problem.goalDecidable_mk, Problem.stepCost_mk, id]
    norm_num [tiedGoal_a, tiedGoal_g, not_tiedGoal_s, not_tiedGoal_b,
      tiedGoalRank, tiedGoalStep, tiedGoalCost, List.foldlM, List.foldl,
      List.find?, List.filter, List.map, List.zipIdx, List.append, HAppend.hAppend, Append.append,
      -List.append_eq, Bind.bind, Pure.pure, Except.bind, Except.pure, throw, throwThe,
      MonadExceptOf.throw, List.drop, List.head?, List.eraseIdx, List.min?, min_def,
      Prod.Lex.toLex_le_toLex, Prod.Lex.le_iff]
    rfl)

-- The route through `b` reaches `a` at cost 2, worse than the original cost 1.
-- The original `a` stays ahead of the tied goal `g`, which has cost 4.
example : tiedGoalSearch 1 = some (some 1) := by
  replay_tied_goals

-- The same arrival improves `a` from 5 to 2, but `g` was inserted before this replacement.
-- Thus the first of the tied goals removed is `g`, of cost 4, not `a`, of cost 2.
example : tiedGoalSearch 5 = some (some 4) := by
  replay_tied_goals

-- Equal-cost arrivals must also keep the first path and its place in the frontier.
example : tiedGoalSearch 2 = some (some 2) := by
  replay_tied_goals

-- Tree mode retains the original `a` as well as the later route to `a`.
-- In FIFO order the original wins; when the cheaper route is scored ahead, it wins instead.
example : tiedGoalSearch 5 none = some (some 5) := by
  replay_tied_goals

example : tiedGoalSearch 5 none true = some (some 2) := by
  replay_tied_goals

end Cslib.Planning.DeterministicSearch
