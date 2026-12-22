/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Tactic

/-!
# Last-departure routes of a finite walk

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.4.2, Definition 2.48, p. 35, for walks on digraphs and the
hitting time. The cited page does not contain the last-occurrence clock, the routing table or the
routing theorem; they are defined and proved here. This pathwise routing certificate uses the
completed trace, not a probability law for random spanning trees. -/

@[expose] public section
namespace MathlibExt.Probability.WalkLastDepartureRouting
variable {V : Type*} [DecidableEq V]

/-- **Last visit on a finite trace.** Read the walk only through the specified deadline.
On an unvisited state the returned index is zero by convention and has no routing meaning.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.4.2, Definition 2.48, p. 35, for walks on digraphs and the
hitting time. The cited page does not contain the last-occurrence clock; it is defined here, on a
completed finite trace. -/
def clock (x : ℕ → V) (n : ℕ) (v : V) := Nat.findGreatest (fun k ↦ x k=v) n

/-- **Last-departure routing table.** Keep the endpoint fixed. For every other visited
vertex retain the successor just after its last occurrence. The value on an unvisited vertex
is irrelevant. Only visited nonterminal entries represent directed edges of the walk.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.4.2, Definition 2.48, p. 35, for walks on digraphs and the
hitting time. The cited page does not contain the routing table; it is defined here, retaining a
single step per visited nonterminal state using the whole trajectory. -/
def next (x : ℕ → V) (n : ℕ) (v : V) := if v=x n then v else x (clock x n v+1)

/-- **Following last departures cannot cycle away from the endpoint.** On a finite
trace in a type with decidable equality, every visited nonterminal vertex follows an actual
step to a vertex whose last occurrence is strictly later. Starting at any visited vertex,
iterating for the remaining time after its last occurrence reaches the endpoint. The trace
need not be simple or cover all vertices. The endpoint self-loop is a routing convention,
not an assumption on graph edges.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.4.2, Definition 2.48, p. 35, for walks on digraphs and the
hitting time. The cited page does not contain the routing theorem; it is proved here. This
deterministic certificate neither samples a spanning tree nor requires reversibility or a transition
law. -/
theorem routes (x : ℕ → V) (n : ℕ) :
    (∀ v,(∃ t ≤ n, x t = v) → v ≠ x n →
      ∃ t < n,x t=v ∧ x (t+1)=next x n v ∧ clock x n v < clock x n (next x n v)) ∧
      ∀ v,(∃ t ≤ n, x t = v) → (next x n)^[n-clock x n v] v=x n := by
  let seen := fun v ↦ ∃ t ≤ n, x t = v
  have atLast v (h : seen v) : x (clock x n v)=v := by
    obtain ⟨t,le,h⟩ := h; exact Nat.findGreatest_spec (P := fun k ↦ x k=v) le h
  have step v (h : seen v) (ne : v ≠ x n) : ∃ t < n,x t=v ∧ x (t+1)=next x n v ∧
      clock x n v < clock x n (next x n v) := by
    let t := clock x n v; have eq := atLast v h; have le : t ≤ n := Nat.findGreatest_le n
    have lt : t<n := lt_of_le_of_ne le (fun e ↦ ne (eq.symm.trans (congrArg x e)))
    have hs : x (t+1)=next x n v := by simp [next,ne,t]
    exact ⟨t,lt,eq,hs,lt_of_lt_of_le (Nat.lt_succ_self t)
      (Nat.le_findGreatest (P := fun k ↦ x k=next x n v) lt hs)⟩
  refine ⟨step,?_⟩
  have arrive (k : ℕ) (v : V) (h : seen v) (enough : n-clock x n v ≤ k) :
      (next x n)^[k] v=x n := by
    induction k generalizing v with
    | zero =>
      have le : clock x n v ≤ n := Nat.findGreatest_le n
      have eq : clock x n v=n := by omega
      exact (atLast v h).symm.trans (congrArg x eq)
    | succ k ih =>
      rw [Function.iterate_succ_apply]; by_cases endpt : v=x n
      · subst v; have fixed : next x n (x n)=x n := by simp [next]
        rw [fixed]; exact Function.IsFixedPt.iterate fixed k
      · obtain ⟨t,lt,_,edge,rise⟩ := step v h endpt
        exact ih _ ⟨t+1,lt,edge⟩ (by omega)
  exact fun v h ↦ arrive _ v h le_rfl

end MathlibExt.Probability.WalkLastDepartureRouting
