/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Planning.DeterministicSearch
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Iterative deepening depth-first tree search

The machine generates one child at a time and descends before considering its siblings.
Each stack frame stores its parent, incoming action, untried sibling actions, and remaining
depth. Action paths are separate tree occurrences even when they reach the same state.
The action-order oracle is input; its implementation and state representations are outside
the node-space model. The execution trace is a logical witness, not stored search history.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Planning.DeterministicSearch.IterativeDeepening

/-- A complete, duplicate-free finite enumeration also fixes the order of exploration. -/
structure ActionOrder {State : Type*} (P : Problem State) where
  actions (s : State) : List (P.Action s)
  nodup (s : State) : (actions s).Nodup
  complete (s : State) (a : P.Action s) : a ∈ actions s

/-- The active path, with untried siblings saved at each ancestor. -/
inductive Stack {State : Type*} (P : Problem State) : State → Type _ where
  | root : Stack P P.initial
  | push {s : State} (parent : Stack P s) (action : P.Action s)
      (siblings : List (P.Action s)) (remaining : Nat) : Stack P (P.step s action)

def Stack.liftSolution {State : Type*} {P : Problem State} {s : State} :
    Stack P s → P.Solution s → P.Solution P.initial
  | .root, solution => solution
  | .push parent action _ _, solution =>
      parent.liftSolution ⟨.cons action solution.val, solution.property⟩

/-- Live path nodes plus pending successor slots; each slot stores one applicable action. -/
def Stack.retained {State : Type*} {P : Problem State} {s : State} : Stack P s → Nat
  | .root => 1
  | .push parent _ siblings _ => parent.retained + 1 + siblings.length

inductive Cursor {State : Type*} (P : Problem State) where
  | search {s : State} (path : Stack P s) (remaining : Nat) (pending : List (P.Action s))
  | backtrack {s : State} (path : Stack P s)
  | found (solution : P.Solution P.initial)

/-- Generation immediately tests the goal, including at remaining depth zero. -/
def enter {State : Type*} {P : Problem State} (order : ActionOrder P)
    {s : State} (path : Stack P s) (remaining : Nat) : Cursor P :=
  letI := P.goalDecidable
  if h : P.goal s then
    .found (path.liftSolution ⟨.nil s, h⟩)
  else
    .search path remaining (if remaining = 0 then [] else order.actions s)

def Cursor.retained {State : Type*} {P : Problem State} : Cursor P → Nat
  | .search path _ pending => path.retained + pending.length
  | .backtrack path => path.retained
  | .found solution => solution.val.states.length

structure Configuration {State : Type*} (P : Problem State) where
  limit : Nat
  cursor : Cursor P
  generated : Nat

/-- Start with limit zero and count its generated root. -/
def initial {State : Type*} {P : Problem State} (order : ActionOrder P) : Configuration P :=
  ⟨0, enter order .root 0, 1⟩

/-- Exhausting an iteration starts the next limit with a newly generated root. -/
def step {State : Type*} {P : Problem State} (order : ActionOrder P)
    (c : Configuration P) : Option (Configuration P) :=
  match c.cursor with
  | .found _ => none
  | .search path 0 _ => some { c with cursor := .backtrack path }
  | .search path (_ + 1) [] => some { c with cursor := .backtrack path }
  | .search path (n + 1) (a :: rest) =>
      some { c with cursor := enter order (.push path a rest n) n,
                    generated := c.generated + 1 }
  | .backtrack .root =>
      some ⟨c.limit + 1, enter order .root (c.limit + 1), c.generated + 1⟩
  | .backtrack (.push parent _ [] _) => some { c with cursor := .backtrack parent }
  | .backtrack (.push parent _ (a :: rest) n) =>
      some { c with cursor := enter order (.push parent a rest n) n,
                    generated := c.generated + 1 }

/-- A finite execution of the specified machine ending at its first returned solution. -/
structure CompletedRun {State : Type*} {P : Problem State} (order : ActionOrder P) where
  steps : Nat
  trace : Fin (steps + 1) → Configuration P
  starts : trace 0 = initial order
  advances (k : Fin steps) : step order (trace k.castSucc) = some (trace k.succ)
  solution : P.Solution P.initial
  finishes : (trace (Fin.last steps)).cursor = .found solution

/-- **Iterative deepening finds a shortest plan with bounded generation and space.**
For a complete finite action order with at most `b ≥ 1` actions at each state, if the minimum
solution depth is `d`, the machine completes at limit `d` with exactly `d` actions. Its total
generation, counting the root once per iteration, is at most
`∑ i ∈ Finset.range (d + 1), (d + 1 - i) * b ^ i`. There is a uniform constant bounding
retained search records by `C * (1 + b * d)`: active path nodes and pending successor slots
are counted, including the returned plan, but the logical trace is not retained. This is the
`O(bd)` node-space bound for positive depth, with an additive root at zero depth. At `d = 0`
the initial goal test returns the empty plan, generating only the root and taking no steps.
The finite enumeration supplies finiteness without requiring a finite state type. Depth
counts actions; step costs need no further assumptions.

R. E. Korf, *Depth-first iterative-deepening: an optimal admissible tree search*,
Artificial Intelligence 27 (1985), 97–109, §4, pp. 100–101,
https://doi.org/10.1016/0004-3702(85)90084-0. Korf's displayed count omits roots. -/
theorem_wanted iterativeDeepening_guarantee :
    ∃ C : Nat, 1 ≤ C ∧
      ∀ {State : Type*} (P : Problem State) (order : ActionOrder P) (b d : Nat),
        (hb : 1 ≤ b) →
        (hbranch : ∀ s, (order.actions s).length ≤ b) →
        (hexists : ∃ solution : P.Solution P.initial,
          solution.val.states.length = d + 1) →
        (hmin : ∀ solution : P.Solution P.initial,
          d + 1 ≤ solution.val.states.length) →
        ∃ run : CompletedRun order,
          (run.trace (Fin.last run.steps)).limit = d ∧
          run.solution.val.states.length = d + 1 ∧
          (run.trace (Fin.last run.steps)).generated ≤
            ∑ i ∈ Finset.range (d + 1), (d + 1 - i) * b ^ i ∧
          (∀ k, (run.trace k).cursor.retained ≤ C * (1 + b * d)) ∧
          (d = 0 → run.solution.val = .nil P.initial ∧
            (run.trace (Fin.last run.steps)).generated = 1 ∧ run.steps = 0)

end Cslib.Planning.DeterministicSearch.IterativeDeepening
