/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Cumulative stack occupancy in a left-before-right parse -/

@[expose] public section
namespace PendingArea

/-- **A production occurrence has zero or two nonterminal children.**
A leaf consumes a terminal-producing variable; a fork expands a binary rule. The order
of the children is fixed, and later calculations use leftmost expansion only.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.7, Theorem 3.7.1, CFG simulation by a pushdown automaton, pp. 120–122,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This forgets labels
from the binary production shapes of the source simulation. -/
inductive Shape where
  | leaf | fork (l r : Shape)
  deriving Repr, DecidableEq

/-- **Emit the change in the number of pending variables at each leftmost expansion.**
True marks a binary rule (one net push) and false a terminal rule (one net pop). This
preorder list has one event for each production occurrence.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.7, Theorem 3.7.1, CFG simulation by a pushdown automaton, pp. 120–122,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is the stack
skeleton of a nonempty leftmost derivation in normal form. -/
def events : Shape → List Bool
  | .leaf => [false] | .fork l r => true::(events l++events r)

/-- **Record the stack size just before each event and return its final size.**
Each event counts once regardless of its arity. A forest below the current subtree
contributes its whole size at every such inspection. Natural subtraction is harmless on
the well-formed event words used in the theorem.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.7, Theorem 3.7.1, CFG simulation by a pushdown automaton, pp. 120–122,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This measures
occupation of the source simulator's pending-variable stack. -/
def scan (k : Nat) : List Bool → List Nat × Nat
  | [] => ([],k) | b::w => let (sizes,stop) := scan (if b then k+1 else k-1) w; (k::sizes,stop)

/-- **Assign each node its number of ancestors at which its path turns left.**
At a left turn the right sibling remains pending; at a right turn it has no pending
sibling from that parent. The initial offset accommodates enclosing left turns.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.7, Theorem 3.7.1, CFG simulation by a pushdown automaton, pp. 120–122,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is a shape
statistic for leftmost evaluation, not all possible derivation orders. -/
def turns : Shape → Nat → List Nat
  | .leaf,k => [k] | .fork l r,k => k::(turns l (k+1)++turns r k)

/-- **Sum the sizes of the left subtrees over all binary rule occurrences.**
Every node in such a subtree contributes one extra occupied cell for that right sibling.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.7, Theorem 3.7.1, CFG simulation by a pushdown automaton, pp. 120–122,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This aggregate is
derived from the pending-symbol simulation. -/
def extra : Shape → Nat
  | .leaf => 0 | .fork l r => (events l).length+extra l+extra r

/-- **Stack occupancy equals the ambient base plus one plus the number of left turns.**
Starting with the root above $k$ pending symbols, the scan leaves exactly those $k$ cells
at completion. Summing all inspected heights charges the base $k+1$ at every occurrence
plus one unit per node in every left subtree. This measures total stack occupancy over
time rather than just the peak number of cells.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.7, Theorem 3.7.1, CFG simulation by a pushdown automaton, pp. 120–122,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source tracks
pending variables while deriving leftmost. The per-node and summed area identities are proved
here for a fixed shape. -/
theorem area (t : Shape) (k : Nat) :
    scan (k+1) (events t)=(turns t (k+1),k) ∧
    (scan (k+1) (events t)).1.sum=(k+1)*(events t).length+extra t := by
  have cat (u v : List Bool) (s : Nat) : scan s (u++v)=
      ((scan s u).1++(scan (scan s u).2 v).1,(scan (scan s u).2 v).2) := by
    induction u generalizing s with
    | nil => simp [scan]
    | cons a u ih => simp [scan,ih]
  have one (u : Shape) (s : Nat) : scan (s+1) (events u)=(turns u (s+1),s) := by
    induction u generalizing s with
    | leaf => simp [events,scan,turns]
    | fork l r il ir => simp [events,turns,scan,cat,il (s+1),ir s]
  have sum (u : Shape) (s : Nat) : (turns u s).sum=s*(events u).length+extra u := by
    induction u generalizing s with
    | leaf => simp [turns,events,extra]
    | fork l r il ir => simp [events,turns,extra,il,ir]; ring
  exact ⟨one ..,by rw [one]; exact sum ..⟩

end PendingArea
