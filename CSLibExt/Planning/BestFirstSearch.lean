/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.DeterministicSearch
public import Mathlib.Order.Prod.Lex.Basic
import CSLibExt.Algorithms.Lean.Sort.Selection

/-!
# Generic best-first tree/graph search

This module defines a fuel-bounded search on a deterministic problem given an ordered finite list
of all applicable actions at each state. The evaluation function may use the state, legal plan,
and accumulated cost; it need not rank nodes by cost. Graph mode keeps a least-cost table and
lets the caller choose whether to reopen closed states. The state type need not be finite.

## References

* Peter E. Hart, Nils J. Nilsson and Bertram Raphael, *A Formal Basis for the Heuristic
  Determination of Minimum Cost Paths*, IEEE Transactions on Systems Science and Cybernetics
  4(2) (1968), 100–107, §II-A, “Search Algorithm A*”, p. 102. The search below abstracts that
  algorithm's minimum-score selection and goal test on removal. It uses insertion order rather
  than goal preference on ties, makes reopening configurable on strict improvement of path cost,
  and adds tree mode and a fuel bound.
-/

set_option autoImplicit false

open scoped NNReal

namespace Cslib.Planning.DeterministicSearch

namespace Problem

section

variable {State : Type*} (s₀ : State) (actions : State → Type*)
  (step : ∀ s, actions s → State) (goal : State → Prop) (decGoal : DecidablePred goal)
  (cost : ∀ s, actions s → ℝ≥0)

/-- **Initial state of a constructed problem.** The initial state is the supplied `s₀`. -/
public theorem initial_mk : (Problem.mk s₀ actions step goal decGoal cost).initial = s₀ := rfl

/-- **Action family of a constructed problem.** Its action family is the supplied `actions`. -/
public theorem action_mk : (Problem.mk s₀ actions step goal decGoal cost).Action = actions := rfl

/-- **Transition of a constructed problem.** Its transition function is the supplied `step`. -/
public theorem step_mk : (Problem.mk s₀ actions step goal decGoal cost).step = step := rfl

/-- **Goal of a constructed problem.** Its goal predicate is the supplied `goal`. -/
public theorem goal_mk : (Problem.mk s₀ actions step goal decGoal cost).goal = goal := rfl

/-- **Goal decision of a constructed problem.** Its goal decision function is `decGoal`. -/
public theorem goalDecidable_mk :
    (Problem.mk s₀ actions step goal decGoal cost).goalDecidable = decGoal := rfl

/-- **Step cost of a constructed problem.** Its step cost function is the supplied `cost`. -/
public theorem stepCost_mk : (Problem.mk s₀ actions step goal decGoal cost).stepCost = cost := rfl

end

end Problem

variable {State Score : Type*} (P : Problem State)

/- A node carries its endpoint, a plan prefix represented by its action on a legal suffix, and
   the cost of the prefix. Extending the prefix by an action preserves legality by construction. -/
private abbrev Node := Σ s : State, (P.Plan s → P.Plan P.initial) × ℝ≥0

/- Each reached state stores its least generated cost and whether it is closed. -/
private abbrev Reached (State : Type*) := List (State × ℝ≥0 × Bool)

private abbrev Result := Option (P.Plan P.initial × ℝ≥0)

private def keys (score : State → P.Plan P.initial → ℝ≥0 → Score) (frontier : List (Node P)) :
    List (Score ×ₗ Nat) :=
  frontier.zipIdx.map fun (⟨s, buildPlan, g⟩, i) => toLex (score s (buildPlan (.nil s)) g, i)

private def firstKey [LinearOrder Score] (ks : List (Score ×ₗ Nat)) : Option (Score ×ₗ Nat) :=
  match ks with
  | [] => none
  | k :: ks => some (Cslib.Algorithms.Lean.TimeM.extractMin k ks).ret.1

private theorem firstKey_eq_min? [LinearOrder Score] (ks : List (Score ×ₗ Nat)) :
    firstKey ks = ks.min? := by
  cases ks with
  | nil => rfl
  | cons k ks =>
    change some (Cslib.Algorithms.Lean.TimeM.extractMin k ks).ret.1 = (k :: ks).min?
    symm
    apply List.min?_eq_some_iff.mpr
    obtain ⟨hperm, hk, hks⟩ := Cslib.Algorithms.Lean.TimeM.extractMin_correct k ks
    exact ⟨hperm.mem_iff.mp (List.mem_cons_self ..), fun x hx =>
      (List.mem_cons.mp hx).elim (fun h => h ▸ hk) (hks x)⟩

private noncomputable def enqueue [DecidableEq State] (reopen : Option Bool)
    (pending : List (Node P) × Reached State) (child : Node P) : List (Node P) × Reached State :=
  match reopen with
  | none => (pending.1 ++ [child], [])
  | some allow =>
    let old := pending.2.find? fun entry => decide (entry.1 = child.1)
    if old.any (fun entry => decide (entry.2.1 ≤ child.2.2)) then pending
    else
      let closed := !allow && old.any (fun entry => entry.2.2)
      let reached := (child.1, child.2.2, closed) ::
        pending.2.filter (fun entry => decide (entry.1 ≠ child.1))
      if closed then (pending.1, reached)
      else (pending.1.filter (fun node => decide (node.1 ≠ child.1)) ++ [child], reached)

private noncomputable def advance [DecidableEq State] (actions : ∀ s, List (P.Action s))
    (reopen : Option Bool) (select : List (Node P) → Option (Score ×ₗ Nat))
    (pending : List (Node P) × Reached State) :
    Except (Result P) (List (Node P) × Reached State) := do
  let some key := select pending.1 | throw none
  let i := (ofLex key).2
  let some ⟨s, buildPlan, g⟩ := (pending.1.drop i).head? | throw none
  let _ := P.goalDecidable
  if P.goal s then throw (some (buildPlan (.nil s), g))
  else
    let reached := pending.2.map fun entry =>
      if entry.1 = s then (entry.1, entry.2.1, true) else entry
    let children := (actions s).map fun a =>
      (⟨P.step s a, (fun tail => buildPlan (.cons a tail)), g + P.stepCost s a⟩ : Node P)
    return children.foldl (enqueue P reopen) (pending.1.eraseIdx i, reached)

/-- **Generic best-first tree/graph search.** Given a deterministic problem `P` on a state type
with decidable equality, `actions s` lists every applicable action at `s` exactly once. The
function `score` takes values in a linearly ordered type and may use the node's state, legal plan
from `P.initial`, and finite nonnegative cost (zero at the root, increased by each step cost).

The frontier starts with only the root. In at most `fuel` removals, search picks a node of minimum
score, breaking ties by earliest insertion, and tests for a goal only on removal. Otherwise it
processes the successors in action-list order. `reopen = none` selects tree search, which enqueues
all children without recording reached states. `reopen = some allow` selects graph search: it tracks
the least generated cost for each reached state, rejects equal or worse arrivals, and replaces an
open node on a strict improvement. A strictly better arrival at a closed state updates the recorded
cost, but is enqueued only if `allow = true`. Replacements and reinsertions receive a new position
in insertion order.

`some (some (plan, cost))` returns the selected goal's plan and cost; `some none` means the
frontier is empty, including when the last removal empties it; `none` means no fuel remains with
a nonempty frontier (in particular at the root with zero fuel, even if it is a goal). This is a
bounded execution, not an optimality or unbounded termination guarantee.

Source: Peter E. Hart, Nils J. Nilsson and Bertram Raphael, *A Formal Basis for the Heuristic
Determination of Minimum Cost Paths*, §II-A, “Search Algorithm A*”, p. 102 (1968); abstracted
score, insertion-order ties, configurable reopening by path cost, tree mode, and fuel as above. -/
public noncomputable def bestFirst [DecidableEq State] [LinearOrder Score]
    (actions : ∀ s, List (P.Action s)) (_nodup : ∀ s, (actions s).Nodup)
    (_cover : ∀ s a, a ∈ actions s) (score : State → P.Plan P.initial → ℝ≥0 → Score)
    (reopen : Option Bool) (fuel : Nat) : Option (Option (P.Plan P.initial × ℝ≥0)) :=
  let initial := ([⟨P.initial, id, 0⟩], if reopen.isSome then [(P.initial, 0, false)] else [])
  let step := advance P actions reopen (fun frontier => firstKey (keys P score frontier))
  match (List.replicate fuel ()).foldlM (fun pending _ => step pending) initial with
  | .error result => some result
  | .ok (frontier, _) => if frontier.isEmpty then some none else none

/-- **Replay of a bounded best-first search.** For a deterministic problem with decidable state
equality, a complete duplicate-free enumeration of each action type, and a linearly ordered score,
`bestFirst` agrees with the following finite replay. Its pending nodes are tuples of endpoint,
plan-prefix function, and cost. The replay selects by the minimum of the list of (score, frontier
index) keys, folds child admission in action-list order, and stops on a goal or empty frontier.
The optional Boolean determines tree mode or graph mode with the chosen reopening policy. On
finishing the fuel list without an early result, an empty frontier is failure, not exhaustion. -/
public theorem bestFirst_eq_replay [DecidableEq State] [LinearOrder Score]
    (actions : ∀ s, List (P.Action s)) (nodup : ∀ s, (actions s).Nodup)
    (cover : ∀ s a, a ∈ actions s) (score : State → P.Plan P.initial → ℝ≥0 → Score)
    (reopen : Option Bool) (fuel : Nat) :
    bestFirst P actions nodup cover score reopen fuel =
      let initial :=
        ([⟨P.initial, id, 0⟩], if reopen.isSome then [(P.initial, 0, false)] else [])
      let step (pending : List (Σ s : State, (P.Plan s → P.Plan P.initial) × ℝ≥0) ×
          List (State × ℝ≥0 × Bool)) : Except (Option (P.Plan P.initial × ℝ≥0)) _ := do
        let ks : List (Score ×ₗ Nat) := pending.1.zipIdx.map
          fun (⟨s, buildPlan, g⟩, i) => toLex (score s (buildPlan (.nil s)) g, i)
        let some key := List.min? ks | throw none
        let i := (ofLex key).2
        let some ⟨s, buildPlan, g⟩ := (pending.1.drop i).head? | throw none
        let _ := P.goalDecidable
        if P.goal s then throw (some (buildPlan (.nil s), g))
        else
          let reached := pending.2.map fun entry =>
            if entry.1 = s then (entry.1, entry.2.1, true) else entry
          let children := (actions s).map fun a =>
            (⟨P.step s a, (fun tail => buildPlan (.cons a tail)), g + P.stepCost s a⟩ :
              Σ s : State, (P.Plan s → P.Plan P.initial) × ℝ≥0)
          return children.foldl (fun pending child =>
            match reopen with
            | none => (pending.1 ++ [child], [])
            | some allow =>
              let old := pending.2.find? fun entry => decide (entry.1 = child.1)
              if old.any (fun entry => decide (entry.2.1 ≤ child.2.2)) then pending
              else
                let closed := !allow && old.any (fun entry => entry.2.2)
                let reached := (child.1, child.2.2, closed) ::
                  pending.2.filter (fun entry => decide (entry.1 ≠ child.1))
                if closed then (pending.1, reached)
                else (pending.1.filter (fun node => decide (node.1 ≠ child.1)) ++ [child], reached))
            (pending.1.eraseIdx i, reached)
      match (List.replicate fuel ()).foldlM (fun pending _ => step pending) initial with
      | .error result => some result
      | .ok (frontier, _) => if frontier.isEmpty then some none else none := by
  unfold bestFirst advance keys enqueue
  simp only [firstKey_eq_min?]
  rfl

end Cslib.Planning.DeterministicSearch
