/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import CSLibExt.Complexity.BooleanFunctions.OSSS
import Mathlib.Tactic

/-! # Space accounting for downward oracle recursion

The local computation of an input is a decision tree `StatMech.OSSS.DecisionTree I`: a leaf
returns a Boolean decision, and a node submits one query and continues with its first subtree
if the answer is true and with its second subtree otherwise.
-/

@[expose] public section
namespace DescendOracle

open StatMech.OSSS (DecisionTree)

/-- **Evaluate a local decision tree, recording peak child-call space.**
The oracle supplies both the answer and its space use. The first query finishes before the
continuation starts, so their storage costs combine by maximum. The caller's own frame is
charged separately and remains live throughout both stages.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 8 exercises, Exercise 9, p. 167,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the depth-first space
convention in the downward simulation. -/
def localRun {I : Type*} (oracle : I → Bool × Nat) : DecisionTree I → Bool × Nat
  | .leaf b => (b,0)
  | .node q r l => let (b,h) := oracle q
                  let z := if b then localRun oracle r else localRun oracle l
                  (z.1,max h z.2)

/-- **Unroll the same reduction recursively up to a frame budget.**
A zero remaining frame count returns a dummy result. With positive fuel, use the local
decision tree of this input and answer its queries by the smaller-fuel evaluator, adding only the
current frame's charge to the peak nested charge.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 8 exercises, Exercise 9, p. 167,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is a bounded implementation of
recursive downward queries for the exercise. -/
def execute {I : Type*} (dir : I → DecisionTree I) (frame : I → Nat) : Nat → I → Bool × Nat
  | 0,_ => (false,0)
  | n+1,x => let z := localRun (execute dir frame n) (dir x); (z.1,frame x+z.2)

/-- **Require every possible local query to satisfy a predicate.**
Both continuations must satisfy the predicate, including one not reached on a given input.
Leaves have no queries. With strict rank decrease this gives an input-independent guard
against exhausting the recursive fuel.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 8 exercises, Exercise 9, p. 167,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise requires oracle access
only below the current input length. -/
def guarded {I : Type*} (p : I → Prop) : DecisionTree I → Prop
  | .leaf _ => True
  | .node q r l => p q ∧ guarded p l ∧ guarded p r

private theorem replace {I : Type*} (L : I → Bool) (o : I → Bool × Nat) (b : DecisionTree I)
    (k : Nat)
    (h : guarded (fun q => (o q).1 = L q ∧ (o q).2 ≤ k) b) :
    (localRun o b).1=(localRun (fun q => (L q, 0)) b).1 ∧ (localRun o b).2 ≤ k := by
  induction b with
  | leaf => simp [localRun]
  | node q r l ir il =>
    obtain ⟨⟨v,c⟩,hl,hr⟩ := h; have a := il hl; have b := ir hr
    cases e : L q <;> simp_all [localRun]

/-- **Descending queries give the right decision with additive peak space over the ranks.**
Assume that for every input $x$ of rank $j$ the frame charge of $x$ is at most $w(j)$, every
query in the local tree of $x$ (on both branches of every node, reached or not) has rank
strictly below $j$, and the local tree of $x$ returns $L(x)$ when its queries are answered by
the true language $L$. Then for an input $x$ of rank $r$ and any fuel strictly above $r$, the
result is $L(x)$ and the computed peak is at most the sum of $w(i)$ for $i = 0, \dots, r$, even
if the tree queries many smaller inputs sequentially. Taking polynomial rank charges and input
length as rank gives the space accounting, not a uniform machine implementation.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 8 exercises, Exercise 9, p. 167,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise requests a
polynomial-space simulation. Here the correctness and peak bound are proved under explicit
local-frame assumptions. -/
theorem simulation {I : Type*} (rank frame : I → Nat) (w : Nat → Nat) (dir : I → DecisionTree I)
    (L : I → Bool) (space : ∀ x, frame x ≤ w (rank x))
    (smaller : ∀ x, guarded (fun q => rank q < rank x) (dir x))
    (valid : ∀ x, (localRun (fun q => (L q, 0)) (dir x)).1 = L x) (fuel : Nat) (x : I)
    (enough : rank x < fuel) :
    (execute dir frame fuel x).1 = L x ∧ (execute dir frame fuel x).2 ≤
      ∑ j ∈ Finset.range (rank x+1), w j := by
  have mono {p q : I → Prop} (h : ∀ i, p i → q i) (b : DecisionTree I) (g : guarded p b) :
      guarded q b := by
    induction b with
    | leaf => trivial
    | node i r l ir il => exact ⟨h i g.1,il g.2.1,ir g.2.2⟩
  induction fuel generalizing x with
  | zero => omega
  | succ n ih =>
    have fix := replace L (execute dir frame n) (dir x) (∑ j ∈ Finset.range (rank x), w j) (by
      apply mono _ _ (smaller x); intro i h; obtain ⟨v,c⟩ := ih i (by omega); refine ⟨v,c.trans ?_⟩
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
    simp only [execute,Finset.sum_range_succ]
    exact ⟨fix.1.trans (valid x),by have := space x; omega⟩

end DescendOracle
