/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.DeterministicSearch
public import Mathlib.Data.FinEnum
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Generic best-first tree/graph search

This module defines a fuel-bounded search on a deterministic problem with decidable state equality
and an ordered finite enumeration of all applicable actions at each state. The evaluation function
may use the state, legal plan, and accumulated cost; it need not rank nodes by cost. Graph mode
keeps a least-cost table and lets the caller choose whether to reopen closed states. The state type
need not be finite. `BestFirst.Frontier.advance` exposes a single search step for invariants about
open nodes and reached states; `BestFirst.run` iterates it with a fuel bound.

## References

* Peter E. Hart, Nils J. Nilsson and Bertram Raphael, *A Formal Basis for the Heuristic
  Determination of Minimum Cost Paths*, IEEE Transactions on Systems Science and Cybernetics
  4(2) (1968), 100–107, §II-A, “Search Algorithm A*”, p. 102. The search below abstracts that
  algorithm's minimum-score selection and goal test on removal. It uses insertion order rather
  than goal preference on ties, makes reopening configurable on strict improvement of path cost,
  and adds tree mode and a fuel bound.
-/

@[expose] public section

set_option autoImplicit false

open scoped NNReal

namespace Cslib.Planning.DeterministicSearch

namespace BestFirst

/-- **Best-first search mode.** Tree search keeps every child. Graph search tracks the cheapest
arrival per state and permits reinserting a closed state on a strict cost improvement exactly when
`reopen` is true. -/
inductive Mode where
  /-- **Tree mode.** Keep every generated child. -/
  | tree
  /-- **Graph mode.** Use reached-state costs; `reopen` controls reinsertion of closed states. -/
  | graph (reopen : Bool)

/-- **Outcome of bounded best-first search.** Success packages a legal plan from `P.initial` and
its recorded cost. A search returns failure for an empty frontier, and exhaustion at zero fuel
with a nonempty frontier. -/
inductive Outcome {State : Type*} (P : Problem State) where
  /-- **Success.** Return a plan from the initial state and its recorded cost. -/
  | success (plan : P.Plan P.initial) (cost : ℝ≥0)
  /-- **Failure.** There are no more open nodes. -/
  | failure
  /-- **Exhaustion.** There are open nodes but no fuel left. -/
  | exhausted

/-- **Best-first search node.** A node packages an endpoint, a function extending a legal suffix
from that endpoint back to `P.initial`, and a recorded nonnegative cost. The search initializes
these with the identity and zero and extends the prefix and cost together; arbitrary values of
this type do not enforce that invariant. -/
structure Node {State : Type*} (P : Problem State) where
  /-- The node's endpoint. -/
  state : State
  /-- Prepend the recorded prefix to a legal suffix from `state`. -/
  prefixPlan : P.Plan state → P.Plan P.initial
  /-- The stored nonnegative cost. -/
  cost : ℝ≥0

/-- **Best-first frontier.** The state of the loop is a list of open nodes in insertion order and
an association list of triples `(state, cost, closed)`. In a graph run, the table records each
reached state's least generated cost and whether it is closed; in a tree run it stays empty.
The type itself imposes no consistency or uniqueness conditions. -/
structure Frontier {State : Type*} (P : Problem State) where
  /-- The open nodes, from earliest to latest insertion. -/
  openNodes : List (Node P)
  /-- Entries are `(state, best cost so far, closed flag)` in a graph run. -/
  reached : List (State × ℝ≥0 × Bool)

variable {State Score : Type*} (P : Problem State)

namespace Node

/-- **Endpoint of a constructed node.** The endpoint is the supplied state. -/
theorem state_mk (s : State) (prefixPlan : P.Plan s → P.Plan P.initial) (g : ℝ≥0) :
    (Node.mk s prefixPlan g).state = s := rfl

/-- **Cost of a constructed node.** The recorded cost is the supplied `g`. -/
theorem cost_mk (s : State) (prefixPlan : P.Plan s → P.Plan P.initial) (g : ℝ≥0) :
    (Node.mk s prefixPlan g).cost = g := rfl

end Node

namespace Frontier

/-- **Initial best-first frontier.** Open only the root at zero cost. The reached table is empty
in tree mode and contains the root, marked open with cost zero, in either graph mode. -/
def initial : Mode → Frontier P
  | .tree => ⟨[⟨P.initial, id, 0⟩], []⟩
  | .graph _ => ⟨[⟨P.initial, id, 0⟩], [(P.initial, 0, false)]⟩

/-- **Initial tree frontier.** Only the root is open, and the reached table is empty. -/
theorem initial_tree : initial P .tree = ⟨[⟨P.initial, id, 0⟩], []⟩ := rfl

/-- **Initial graph frontier.** Only the root is open and recorded, at cost zero, for either
reopening setting. -/
theorem initial_graph (allow : Bool) :
    initial P (.graph allow) = ⟨[⟨P.initial, id, 0⟩], [(P.initial, 0, false)]⟩ := rfl

/-- **Minimum-score selection.** From a list of open nodes and a score in a linearly ordered
 type, select the least lexicographic pair of score and zero-based list index. Return the index,
 or `none` for an empty list. The score sees the endpoint, the prefix applied to the empty suffix,
 and the stored cost. -/
def select [LinearOrder Score] (score : State → P.Plan P.initial → ℝ≥0 → Score)
    (nodes : List (Node P)) : Option Nat :=
  let keys := nodes.zipIdx.map fun (⟨s, buildPlan, g⟩, i) =>
    toLex (score s (buildPlan (.nil s)) g, i)
  (List.min? keys).map fun key => (ofLex key).2

/-- **Index of the minimum frontier key.** For a linearly ordered score, selection projects the
index from the minimum of the list of lexicographic `(score, index)` keys, and yields `none` if
there is no key. -/
theorem select_eq [LinearOrder Score] (score : State → P.Plan P.initial → ℝ≥0 → Score)
    (nodes : List (Node P)) : select P score nodes =
      ((nodes.zipIdx.map fun (⟨s, buildPlan, g⟩, i) =>
        (toLex (score s (buildPlan (.nil s)) g, i) : Score ×ₗ Nat)).min?).map
        (fun key => (ofLex key).2) := rfl

/-- **Admit a child to the frontier.** With decidable state equality, tree mode appends the
child and clears the table. Graph mode consults the first table entry for the child's state. An
equal or higher cost leaves the frontier unchanged. Otherwise the new cost replaces all table
entries for that state at the front of the table. If the state was closed and reopening is disabled,
it stays closed and the open list is unchanged; otherwise all old open nodes for that state are
removed and the child is appended with its table entry marked open. -/
noncomputable def enqueue [DecidableEq State] (mode : Mode) : Frontier P → Node P → Frontier P
  | ⟨nodes, reached⟩, child@⟨s, _, g⟩ =>
    match mode with
    | .tree => ⟨nodes ++ [child], []⟩
    | .graph allow =>
      let old := reached.find? fun entry => decide (entry.1 = s)
      if old.any (fun entry => decide (entry.2.1 ≤ g)) then ⟨nodes, reached⟩
      else
        let closed := !allow && old.any (fun entry => entry.2.2)
        let reached' := (s, g, closed) :: reached.filter (fun entry => decide (entry.1 ≠ s))
        let nodes' := nodes.filter (fun node => decide (node.state ≠ s)) ++ [child]
        ⟨if closed then nodes else nodes', reached'⟩

/-- **Tree admission.** With decidable state equality, adding any child in tree mode appends it
after all open nodes and clears the reached table. -/
theorem enqueue_tree [DecidableEq State] (nodes : List (Node P))
    (reached : List (State × ℝ≥0 × Bool)) (child : Node P) :
    enqueue P .tree ⟨nodes, reached⟩ child = ⟨nodes ++ [child], []⟩ := by
  cases child
  rfl

/-- **Graph admission.** With decidable state equality, an equal or worse arrival leaves both
lists unchanged. A new or strictly better arrival writes its table entry first; it keeps the
open list unchanged if closed with reopening disabled, and replaces any old open nodes for the
state by appending the child otherwise. The comparison is with the first matching table entry. -/
theorem enqueue_graph [DecidableEq State] (allow : Bool) (nodes : List (Node P))
    (reached : List (State × ℝ≥0 × Bool)) (s : State)
    (buildPlan : P.Plan s → P.Plan P.initial) (g : ℝ≥0) :
    enqueue P (.graph allow) ⟨nodes, reached⟩ ⟨s, buildPlan, g⟩ =
      let old := reached.find? fun entry => decide (entry.1 = s)
      if old.any (fun entry => decide (entry.2.1 ≤ g)) then ⟨nodes, reached⟩
      else
        let closed := !allow && old.any (fun entry => entry.2.2)
        ⟨(if closed then nodes else
          nodes.filter (fun ⟨t, _, _⟩ => decide (t ≠ s)) ++ [⟨s, buildPlan, g⟩]),
          (s, g, closed) :: reached.filter (fun entry => decide (entry.1 ≠ s))⟩ := rfl

/-- **Expand a removed node.** With decidable state equality and a finite enumeration at each
state, mark every matching reached entry closed, then admit all children in enumeration order.
Each child takes one legal action and adds its step cost. The supplied frontier is the one after
removal; expansion does not remove a node or test for a goal. -/
noncomputable def expand [DecidableEq State] [∀ s, FinEnum (P.Action s)] (mode : Mode) :
    Frontier P → Node P → Frontier P
  | ⟨nodes, reached⟩, ⟨s, buildPlan, g⟩ =>
    let closed := reached.map fun entry => if entry.1 = s then (entry.1, entry.2.1, true) else entry
    let children := (FinEnum.toList (P.Action s)).map fun a =>
      (⟨P.step s a, (fun tail => buildPlan (.cons a tail)), g + P.stepCost s a⟩ : Node P)
    children.foldl (enqueue P mode) ⟨nodes, closed⟩

/-- **Expansion is a fold of admissions.** With decidable state equality and a finite ordered
action enumeration, fold child admission over the legal one-action extensions, starting with
the supplied open list and the reached table with the removed state marked closed. -/
theorem expand_eq [DecidableEq State] [∀ s, FinEnum (P.Action s)] (mode : Mode)
    (nodes : List (Node P)) (reached : List (State × ℝ≥0 × Bool)) (s : State)
    (buildPlan : P.Plan s → P.Plan P.initial) (g : ℝ≥0) :
    expand P mode ⟨nodes, reached⟩ ⟨s, buildPlan, g⟩ =
      ((FinEnum.toList (P.Action s)).map fun a =>
        (⟨P.step s a, (fun tail => buildPlan (.cons a tail)), g + P.stepCost s a⟩ : Node P)).foldl
        (enqueue P mode)
        ⟨nodes, reached.map fun entry =>
          if entry.1 = s then (entry.1, entry.2.1, true) else entry⟩ :=
  rfl

/-- **One best-first search step.** With decidable state equality, finite ordered action
enumerations, and a score in a linearly ordered type, select a minimum-score open node, ties by
first position. Return `error failure` if no node is selected and `error (success plan cost)` if
its endpoint is a goal. Otherwise remove that node and return `ok` of its expansion. -/
noncomputable def advance [DecidableEq State] [∀ s, FinEnum (P.Action s)] [LinearOrder Score]
    (score : State → P.Plan P.initial → ℝ≥0 → Score) (mode : Mode) :
    Frontier P → Except (Outcome P) (Frontier P)
  | ⟨nodes, reached⟩ =>
    let selected := (select P score nodes).bind fun i => ((nodes.drop i).head?).map (i, ·)
    match selected with
    | none => .error .failure
    | some (i, node@⟨s, buildPlan, g⟩) =>
      let _ := P.goalDecidable
      if P.goal s then .error (.success (buildPlan (.nil s)) g)
      else .ok (expand P mode ⟨nodes.eraseIdx i, reached⟩ node)

/-- **One step via selection and expansion.** For decidable state equality, an ordered finite
action enumeration at each state, and a linearly ordered score, the selected index determines the
node to test. No selected node gives failure; a selected goal gives success; any other selected
node is removed and expanded. -/
theorem advance_eq [DecidableEq State] [∀ s, FinEnum (P.Action s)] [LinearOrder Score]
    (score : State → P.Plan P.initial → ℝ≥0 → Score) (mode : Mode)
    (nodes : List (Node P)) (reached : List (State × ℝ≥0 × Bool)) :
    advance P score mode ⟨nodes, reached⟩ =
      match (select P score nodes).bind fun i => ((nodes.drop i).head?).map (i, ·) with
      | none => .error .failure
      | some (i, node@⟨s, buildPlan, g⟩) =>
        let _ := P.goalDecidable
        if P.goal s then .error (.success (buildPlan (.nil s)) g)
        else .ok (expand P mode ⟨nodes.eraseIdx i, reached⟩ node) := rfl

end Frontier

/-- **Fuel-bounded iteration from a frontier.** With decidable state equality, ordered finite
action enumerations and a linearly ordered score, perform at most `fuel` removals. Continue on
an updated frontier, return a terminal step result immediately, and at zero fuel return failure
if no nodes are open and exhaustion otherwise. -/
noncomputable def run [DecidableEq State] [∀ s, FinEnum (P.Action s)] [LinearOrder Score]
    (score : State → P.Plan P.initial → ℝ≥0 → Score) (mode : Mode) :
    Nat → Frontier P → Outcome P
  | 0, ⟨nodes, _⟩ => if nodes.isEmpty then .failure else .exhausted
  | fuel + 1, frontier =>
    match Frontier.advance P score mode frontier with
    | .error result => result
    | .ok frontier' => run score mode fuel frontier'

/-- **Search iteration at zero fuel.** With decidable state equality, finite ordered action
enumerations and a linearly ordered score, no step runs; an empty open list yields failure,
and a nonempty one yields exhaustion. -/
theorem run_zero [DecidableEq State] [∀ s, FinEnum (P.Action s)] [LinearOrder Score]
    (score : State → P.Plan P.initial → ℝ≥0 → Score) (mode : Mode)
    (nodes : List (Node P)) (reached : List (State × ℝ≥0 × Bool)) :
    run P score mode 0 ⟨nodes, reached⟩ = (if nodes.isEmpty then .failure else .exhausted) := rfl

/-- **Search iteration at positive fuel.** With decidable state equality, finite ordered action
enumerations and a linearly ordered score, return the result of a terminal step, or continue from
the step's updated frontier with one less unit of fuel. -/
theorem run_succ [DecidableEq State] [∀ s, FinEnum (P.Action s)] [LinearOrder Score]
    (score : State → P.Plan P.initial → ℝ≥0 → Score) (mode : Mode) (fuel : Nat)
    (frontier : Frontier P) : run P score mode (fuel + 1) frontier =
      match Frontier.advance P score mode frontier with
      | .error result => result
      | .ok frontier' => run P score mode fuel frontier' := rfl

end BestFirst

variable {State Score : Type*} (P : Problem State)

/-- **Generic best-first tree/graph search.** Given a deterministic problem `P` with decidable
state equality and a `FinEnum` of the applicable actions at every state, `score` takes values in
a linearly ordered type and may use a node's state, legal plan from `P.initial`, and finite
nonnegative cost (zero at the root, increased by each step cost).

The frontier starts with only the root. In at most `fuel` removals, search picks a node of minimum
score, breaking ties by earliest insertion, and tests for a goal only on removal. Otherwise it
processes successors in enumeration order. In tree mode all children are enqueued without
recording reached states. Graph mode tracks the least generated cost for each reached state,
rejects equal or worse arrivals, and replaces an open node on a strict improvement. A strictly
better arrival at a closed state updates the recorded cost but is enqueued only if reopening is
enabled. Replacements and reinsertions go to the back of the insertion order.

`success plan cost` returns the selected goal's plan and cost. `failure` means the frontier is
empty, including when the last removal empties it. `exhausted` means there is no fuel and a
nonempty frontier (in particular at the root with zero fuel, even if it is a goal). This is a
bounded execution, not an optimality or unbounded termination guarantee.

Source: Peter E. Hart, Nils J. Nilsson and Bertram Raphael, *A Formal Basis for the Heuristic
Determination of Minimum Cost Paths*, §II-A, “Search Algorithm A*”, p. 102 (1968); abstracted
score, insertion-order ties, configurable reopening by path cost, tree mode, and fuel as above. -/
noncomputable def bestFirst [DecidableEq State] [∀ s, FinEnum (P.Action s)] [LinearOrder Score]
    (score : State → P.Plan P.initial → ℝ≥0 → Score) (mode : BestFirst.Mode)
    (fuel : Nat) : BestFirst.Outcome P :=
  BestFirst.run P score mode fuel (BestFirst.Frontier.initial P mode)

/-- **Best-first search starts at the initial frontier.** For decidable state equality, finite
ordered action enumerations, and a linearly ordered score, search is bounded iteration from the
frontier containing just the root, initialized for the chosen mode. -/
theorem bestFirst_eq_run [DecidableEq State] [∀ s, FinEnum (P.Action s)] [LinearOrder Score]
    (score : State → P.Plan P.initial → ℝ≥0 → Score) (mode : BestFirst.Mode) (fuel : Nat) :
    bestFirst P score mode fuel =
      BestFirst.run P score mode fuel (BestFirst.Frontier.initial P mode) := rfl

end Cslib.Planning.DeterministicSearch
