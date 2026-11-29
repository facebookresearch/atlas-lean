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

private abbrev terminal (goal : Bool) : Problem Unit :=
  Problem.mk () (fun _ => Empty) (fun _ a => nomatch a) (fun _ => goal = true)
    (fun _ => inferInstance) (fun _ a => nomatch a)

open BestFirst

private abbrev terminalEnum (goal : Bool) (s : Unit) : FinEnum ((terminal goal).Action s) := by
  dsimp only [terminal, Problem.action_mk]
  exact FinEnum.empty

private theorem terminalEnum_toList (goal : Bool) (s : Unit) :
    @FinEnum.toList _ (terminalEnum goal s) = [] := by
  dsimp (config := { instances := true }) only [terminalEnum, terminal, Problem.action_mk, id]
  rfl

private noncomputable def terminalSearch (goal : Bool) (fuel : Nat) :=
  @bestFirst Unit Nat (terminal goal) _ (terminalEnum goal) _ (fun _ _ _ => 0) .tree fuel

-- Testing the root uses one removal, even though it has no applicable actions.
example : terminalSearch true 0 = .exhausted := by
  rw [terminalSearch, bestFirst_eq_run, Frontier.initial_tree, run_zero]
  rfl

example : terminalSearch true 1 = .success (.nil ()) 0 := by
  rw [terminalSearch, bestFirst_eq_run, Frontier.initial_tree, run_succ, Frontier.advance_eq,
    Frontier.select_eq]
  dsimp only [terminal, Problem.initial_mk, Problem.goal_mk, Problem.goalDecidable_mk]
  rfl

-- The last allowed removal can establish failure instead of exhaustion.
example : terminalSearch false 1 = .failure := by
  rw [terminalSearch, bestFirst_eq_run, Frontier.initial_tree, run_succ, Frontier.advance_eq,
    Frontier.select_eq]
  dsimp only [terminal, Problem.initial_mk, Problem.goal_mk, Problem.goalDecidable_mk]
  norm_num [Frontier.expand_eq, terminalEnum_toList, run_zero, List.min?, List.head?, List.drop]

private inductive Vertex where
  | s | a | b | g
  deriving DecidableEq

-- All the Boolean fixtures enumerate `false` before `true`.
private abbrev boolEnum : FinEnum Bool :=
  FinEnum.ofNodupList [false, true] (by intro b; cases b <;> decide) (by decide)

private theorem boolEnum_toList : @FinEnum.toList Bool boolEnum = [false, true] := rfl

private abbrev boolProblemEnum (start : Vertex) (step : Vertex → Bool → Vertex)
    (goal : Vertex → Prop) (decGoal : DecidablePred goal) (cost : Vertex → Bool → ℝ≥0) (v : Vertex) :
    FinEnum ((Problem.mk start (fun _ => Bool) step goal decGoal cost).Action v) := by
  dsimp only [Problem.action_mk]
  exact boolEnum

private def boolProblemList (start : Vertex) (step : Vertex → Bool → Vertex)
    (goal : Vertex → Prop) (decGoal : DecidablePred goal) (cost : Vertex → Bool → ℝ≥0) (v : Vertex) :
    List ((Problem.mk start (fun _ => Bool) step goal decGoal cost).Action v) := by
  dsimp only [Problem.action_mk]
  exact [false, true]

private theorem boolProblemEnum_toList (start : Vertex) (step : Vertex → Bool → Vertex)
    (goal : Vertex → Prop) (decGoal : DecidablePred goal) (cost : Vertex → Bool → ℝ≥0) (v : Vertex) :
    @FinEnum.toList _ (boolProblemEnum start step goal decGoal cost v) =
      boolProblemList start step goal decGoal cost v := by
  dsimp (config := { instances := true }) only
    [boolProblemEnum, boolProblemList, Problem.action_mk, id]
  exact boolEnum_toList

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
private abbrev diamond : Problem Vertex :=
  Problem.mk .s (fun _ => Bool) diamondStep (· = .g) (fun _ => inferInstance) diamondCost

private abbrev diamondEnum (v : Vertex) : FinEnum (diamond.Action v) := by
  unfold diamond
  exact boolProblemEnum .s diamondStep (· = .g) (fun _ => inferInstance) diamondCost v

private def diamondAction (v : Vertex) (label : Bool) : diamond.Action v := by
  dsimp only [diamond, Problem.action_mk]
  exact label

private def expensivePlan : diamond.Plan diamond.initial :=
  let origin := diamond.initial
  let a := diamondAction origin false
  let t := diamond.step origin a
  let b := diamondAction t false
  .cons a (.cons b (.nil (diamond.step t b)))

private def cheapPlan : diamond.Plan diamond.initial :=
  let origin := diamond.initial
  let a := diamondAction origin true
  let t := diamond.step origin a
  let b := diamondAction t false
  let u := diamond.step t b
  let c := diamondAction u false
  .cons a (.cons b (.cons c (.nil (diamond.step u c))))

private def aFirst : Vertex → Nat
  | .s | .a => 0
  | .b => 1
  | .g => 2

private def bFirst : Vertex → Nat
  | .s | .b => 0
  | .a => 1
  | .g => 2

private noncomputable def diamondSearch (rank : Vertex → Nat) (mode : Mode) (fuel : Nat) :=
  @bestFirst Vertex Nat diamond _ diamondEnum _ (fun v _ _ => rank v) mode fuel

local macro "replay_diamond" : tactic => `(tactic|
  first
  | rw [bestFirst_eq_run]
    norm_num [bestFirst_eq_run, Frontier.initial_tree, Frontier.initial_graph, run_zero, run_succ,
      Frontier.advance_eq, Frontier.select_eq, Frontier.expand_eq, Frontier.enqueue_tree,
      Frontier.enqueue_graph, Node.state_mk, Node.cost_mk, aFirst, bFirst, diamondStep, diamondCost, expensivePlan, cheapPlan,
      Problem.initial_mk, Problem.action_mk, Problem.step_mk, Problem.goal_mk,
      Problem.goalDecidable_mk, Problem.stepCost_mk, boolProblemEnum_toList, boolProblemList,
      id, List.foldl, List.find?, List.filter,
      List.append, List.map, List.zipIdx, HAppend.hAppend, Append.append, -List.append_eq,
      List.drop, List.head?, List.eraseIdx, List.min?, min_def, Prod.Lex.le_iff]
    try
      first
      | rfl
      | dsimp only [diamondAction, Problem.action_mk, id]
        first | rfl | (constructor <;> rfl))

-- With all scores tied, `s, a, b` are removed before `g`, even though `g` is generated at `a`.
example : diamondSearch (fun _ => 0) .tree 3 = .exhausted := by
  rw [diamondSearch]
  replay_diamond

example : diamondSearch (fun _ => 0) .tree 4 = .success expensivePlan 6 := by
  rw [diamondSearch]
  replay_diamond

-- Without reopening, the removal order is `s, a, b, g` and the original path survives.
example : diamondSearch aFirst (.graph false) 4 = .success expensivePlan 6 := by
  rw [diamondSearch]
  replay_diamond

-- With reopening there is a second removal of `a`; the next goal removal returns the cheap path.
example : diamondSearch aFirst (.graph true) 4 = .exhausted := by
  rw [diamondSearch]
  replay_diamond

example : diamondSearch aFirst (.graph true) 5 = .success cheapPlan 3 := by
  rw [diamondSearch]
  replay_diamond

-- When `b` is chosen before `a`, the cheaper route to open `a` replaces the old one.
example : diamondSearch bFirst (.graph false) 4 = .success cheapPlan 3 := by
  rw [diamondSearch]
  replay_diamond

-- A client can pass a score depending on path cost and consume the plan supplied on success.
example : (match @bestFirst Vertex ℝ≥0 diamond _ diamondEnum _ (fun _ _ cost => cost)
    (.graph false) 4 with
  | .success plan _ => some plan
  | _ => none) = some cheapPlan := by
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

private noncomputable def tiedGoalSearch (direct : ℝ≥0) (mode : Mode := .graph false)
    (favorCheaper : Bool := false) : Option ℝ≥0 := by
  let p := tiedGoalProblem direct
  let enumerates := boolProblemEnum .s tiedGoalStep tiedGoal tiedGoalDecidable (tiedGoalCost direct)
  exact match @bestFirst Vertex Nat p _ enumerates _
      (fun v _ cost => tiedGoalRank favorCheaper v cost) mode 3 with
    | .success _ cost => some cost
    | _ => none

local macro "replay_tied_goals" : tactic => `(tactic|
  first
  | unfold tiedGoalSearch tiedGoalProblem
    dsimp only
    norm_num [bestFirst_eq_run, Frontier.initial_tree, Frontier.initial_graph, run_zero, run_succ,
      Frontier.advance_eq, Frontier.select_eq, Frontier.expand_eq, Frontier.enqueue_tree,
      Frontier.enqueue_graph, Node.state_mk, Node.cost_mk, tiedGoal_a, tiedGoal_g, not_tiedGoal_s, not_tiedGoal_b,
      tiedGoalRank, tiedGoalStep, tiedGoalCost, Problem.initial_mk, Problem.action_mk,
      Problem.step_mk, Problem.goal_mk, Problem.goalDecidable_mk, Problem.stepCost_mk,
      boolProblemEnum_toList, boolProblemList, id, List.foldl, List.find?, List.filter,
      List.map, List.zipIdx, List.append, HAppend.hAppend,
      Append.append, -List.append_eq, List.drop, List.head?, List.eraseIdx, List.min?, min_def,
      Prod.Lex.le_iff]
    try rfl)

-- The route through `b` reaches `a` at cost 2, worse than the original cost 1.
-- The original `a` stays ahead of the tied goal `g`, which has cost 4.
example : tiedGoalSearch 1 = some 1 := by
  replay_tied_goals

-- The same arrival improves `a` from 5 to 2, but `g` was inserted before this replacement.
-- Thus the first of the tied goals removed is `g`, of cost 4, not `a`, of cost 2.
example : tiedGoalSearch 5 = some 4 := by
  replay_tied_goals

-- Equal-cost arrivals must also keep the first path and its place in the frontier.
example : tiedGoalSearch 2 = some 2 := by
  replay_tied_goals

-- Tree mode retains the original `a` as well as the later route to `a`.
-- In FIFO order the original wins; when the cheaper route is scored ahead, it wins instead.
example : tiedGoalSearch 5 .tree = some 5 := by
  replay_tied_goals

example : tiedGoalSearch 5 .tree true = some 2 := by
  replay_tied_goals

end Cslib.Planning.DeterministicSearch
