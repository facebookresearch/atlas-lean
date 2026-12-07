/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.IterativeDeepening
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.NormNum

/-! Semantic tests for depth-limited DFS and iterative deepening. -/

set_option autoImplicit false

open scoped NNReal

namespace Cslib.Planning.DeterministicSearch.IterativeDeepening

private abbrev terminal (goal : Bool) : Problem Unit :=
  Problem.mk () (fun _ => Empty) (fun _ a => nomatch a) (fun _ => goal = true)
    (fun _ => inferInstance) (fun _ a => nomatch a)

private abbrev terminalActions (goal : Bool) (s : Unit) : FinEnum ((terminal goal).Action s) :=
  FinEnum.empty

-- A root goal is generated at limit zero; no later passes run even with a larger cap.
example : search (terminal true) (terminalActions true) 3 = (some ⟨.nil (), rfl⟩, 1) := by
  rfl

-- A non-goal dead end cannot yield a solution. Each allowed pass still generates its root.
example : search (terminal false) (terminalActions false) 2 = (none, 3) := by
  rfl

private inductive Vertex where
  | start | via | longGoal | shortGoal
  deriving DecidableEq

private abbrev action : Vertex → Type
  | .start => Bool
  | .via => Unit
  | .longGoal | .shortGoal => Empty

private def step : (s : Vertex) → action s → Vertex
  | .start, a => if a then .shortGoal else .via
  | .via, _ => .longGoal
  | .longGoal, a | .shortGoal, a => nomatch a

private def goal : Vertex → Bool
  | .longGoal | .shortGoal => true
  | .start | .via => false

private def cost : (s : Vertex) → action s → ℝ≥0
  | .start, a => if a then 5 else 1
  | .via, _ => 1
  | .longGoal, a | .shortGoal, a => nomatch a

private abbrev routes : Problem Vertex :=
  Problem.mk .start action step (fun s => goal s = true) (fun _ => inferInstance) cost

private abbrev routesActions : (s : Vertex) → FinEnum (routes.Action s)
  | .start => FinEnum.ofNodupList [false, true] (by intro a; cases a <;> decide) (by decide)
  | .via => FinEnum.ofNodupList [()] (by intro a; cases a; simp) (by decide)
  | .longGoal | .shortGoal => FinEnum.empty

private def longRoute : routes.Solution routes.initial :=
  ⟨.cons false (.cons () (.nil Vertex.longGoal)), rfl⟩

private def shortRoute : routes.Solution routes.initial := ⟨.cons true (.nil Vertex.shortGoal), rfl⟩

-- With no room to take an action, search reports bounded exhaustion, not global failure.
example : search routes routesActions 0 = (none, 1) := by
  rfl

-- DFS at limit two explores `start → via → longGoal` before it generates `shortGoal`.
example : depthLimited routes routesActions 2 routes.initial = (some longRoute, 3) := by
  rfl

-- The passes at limits zero and one generate respectively one and three nodes. The algorithm
-- stops at the shorter route even though the longer one is cheaper and DFS would find it first.
example : search routes routesActions 2 = (some shortRoute, 4) := by
  rfl

example : longRoute.1.cost < shortRoute.1.cost := by
  change (1 + (1 + 0) : ℝ≥0) < 5 + 0
  norm_num

private abbrev binaryLoop : Problem Unit :=
  Problem.mk () (fun _ => Bool) (fun _ _ => ()) (fun _ => False)
    (fun _ => inferInstance) (fun _ _ => 0)

private abbrev binaryLoopActions (s : Unit) : FinEnum (binaryLoop.Action s) :=
  routesActions .start

-- Different action paths reaching the same state are not merged. The three unsuccessful
-- passes generate 1, 3 and 7 nodes, including the cutoff nodes and each pass's root.
example : search binaryLoop binaryLoopActions 2 = (none, 11) := by
  rfl

end Cslib.Planning.DeterministicSearch.IterativeDeepening
