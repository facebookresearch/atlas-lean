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

private abbrev terminalEnum (goal : Bool) (s : Unit) : FinEnum ((terminal goal).Action s) :=
  FinEnum.empty

private theorem terminalEnum_toList (goal : Bool) (s : Unit) :
    @FinEnum.toList _ (terminalEnum goal s) = [] := rfl

private noncomputable def terminalSearch (goal : Bool) (fuel : Nat) :=
  @bestFirst Unit Nat (terminal goal) _ (terminalEnum goal) _ (fun _ _ _ => 0) .tree fuel

-- Testing the root uses one removal, even though it has no applicable actions.
example : terminalSearch true 0 = .exhausted := by
  rw [terminalSearch, bestFirst_eq_run, Frontier.initial_tree, run_zero]
  rfl

example : terminalSearch true 1 = .success (.nil ()) 0 := by
  rw [terminalSearch, bestFirst_eq_run, Frontier.initial_tree, run_succ, Frontier.advance_eq,
    Frontier.select_eq]
  dsimp only [terminal]
  rfl

-- The last allowed removal can establish failure instead of exhaustion.
example : terminalSearch false 1 = .failure := by
  rw [terminalSearch, bestFirst_eq_run, Frontier.initial_tree, run_succ, Frontier.advance_eq,
    Frontier.select_eq]
  dsimp only [terminal]
  norm_num [Frontier.expand_eq, terminalEnum_toList, run_zero, List.min?, List.head?, List.drop]

private inductive Vertex where
  | s | a | b | g
  deriving DecidableEq

-- All the Boolean fixtures enumerate `false` before `true`.
private abbrev boolEnum : FinEnum Bool :=
  FinEnum.ofNodupList [false, true] (by intro b; cases b <;> decide) (by decide)

private abbrev boolProblemEnum (start : Vertex) (step : Vertex → Bool → Vertex)
    (goal : Vertex → Prop) (decGoal : DecidablePred goal) (cost : Vertex → Bool → ℝ≥0) (v : Vertex) :
    FinEnum ((Problem.mk start (fun _ => Bool) step goal decGoal cost).Action v) := boolEnum

private theorem boolProblemEnum_toList (start : Vertex) (step : Vertex → Bool → Vertex)
    (goal : Vertex → Prop) (decGoal : DecidablePred goal) (cost : Vertex → Bool → ℝ≥0) (v : Vertex) :
    @FinEnum.toList _ (boolProblemEnum start step goal decGoal cost v) = [false, true] := rfl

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

private abbrev diamondEnum (v : Vertex) : FinEnum (diamond.Action v) :=
  boolProblemEnum .s diamondStep (· = .g) (fun _ => inferInstance) diamondCost v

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

private def firstActionRank : diamond.Plan diamond.initial → Nat
  | .nil _ => 0
  | .cons label _ => if label then 0 else 1

private noncomputable def diamondSearch (rank : Vertex → Nat) (mode : Mode) (fuel : Nat) :=
  @bestFirst Vertex Nat diamond _ diamondEnum _ (fun v _ _ => rank v) mode fuel

local macro "replay_diamond" : tactic => `(tactic|
  first
  | rw [bestFirst_eq_run]
    norm_num [bestFirst_eq_run, Frontier.initial_tree, Frontier.initial_graph, run_zero, run_succ,
      Frontier.advance_eq, Frontier.select_eq, Frontier.expand_eq, Frontier.enqueue_tree,
      Frontier.enqueue_graph, Node.state_mk, Node.cost_mk, aFirst, bFirst,
      diamondStep, diamondCost, expensivePlan, cheapPlan, boolProblemEnum_toList, id, List.foldl,
      List.find?, List.filter, List.append, List.map, List.zipIdx, HAppend.hAppend, Append.append,
      -List.append_eq, List.drop, List.head?, List.eraseIdx, List.min?, min_def, Prod.Lex.le_iff]
    try rfl)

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

-- The first action, not the endpoint or cost, gives the second node the smaller score.
-- Scoring empty plans would tie the nodes and select index 0 rather than 1.
example : Frontier.select diamond (fun _ plan _ => firstActionRank plan)
    [⟨.a, fun tail => .cons false tail, 5⟩, ⟨.b, fun tail => .cons true tail, 1⟩] = some 1 := by
  rw [Frontier.select_eq]
  rfl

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
      Frontier.enqueue_graph, Node.state_mk, Node.cost_mk, tiedGoal_a, tiedGoal_g,
      not_tiedGoal_s, not_tiedGoal_b, tiedGoalRank, tiedGoalStep, tiedGoalCost,
      boolProblemEnum_toList, id, List.foldl, List.find?, List.filter,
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

private def closedArrivalCost : Vertex → Bool → ℝ≥0
  | .b, true => 2
  | v, label => diamondCost v label

private abbrev closedArrivalProblem : Problem Vertex :=
  Problem.mk .s (fun _ => Bool) diamondStep (· = .g) (fun _ => inferInstance) closedArrivalCost

private abbrev closedArrivalEnum (v : Vertex) : FinEnum (closedArrivalProblem.Action v) :=
  boolProblemEnum .s diamondStep (· = .g) (fun _ => inferInstance) closedArrivalCost v

private def waitingGoal : Node closedArrivalProblem :=
  ⟨.g, fun tail => .cons false (.cons false tail), 6⟩

-- After removing `s` and `a`, the next node is `b` (cost 1), ahead of `g` (cost 6).
-- Its first action reaches closed `a` at cost 2, replacing 5 in the table without reopening.
-- Its second reaches `a` at cost 3, worse than the new 2. Only `g` stays open.
example : @Frontier.advance Vertex Nat closedArrivalProblem _ closedArrivalEnum _
    (fun v _ _ => aFirst v) (.graph false)
    ⟨[⟨.b, fun tail => .cons true tail, 1⟩, waitingGoal],
      [(Vertex.g, 6, false), (Vertex.b, 1, false), (Vertex.a, 5, true), (Vertex.s, 0, true)]⟩ =
    .ok ⟨[waitingGoal],
      [(Vertex.a, 2, true), (Vertex.g, 6, false), (Vertex.b, 1, true), (Vertex.s, 0, true)]⟩ := by
  norm_num [Frontier.advance_eq, Frontier.select_eq, Frontier.expand_eq, Frontier.enqueue_graph,
    Node.state_mk, Node.cost_mk, aFirst, diamondStep, closedArrivalCost, diamondCost, waitingGoal,
    boolProblemEnum_toList, List.foldl, List.find?, List.filter, List.map, List.zipIdx,
    List.drop, List.head?, List.eraseIdx, List.min?, min_def, Prod.Lex.le_iff]

end Cslib.Planning.DeterministicSearch
