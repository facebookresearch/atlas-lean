/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Space accounting for downward oracle recursion -/

@[expose] public section
namespace DescendOracle

/-- **A local computation whose next question may depend on earlier answers.**
Leaves return a Boolean decision. A node submits one query and continues with the selected
local subtree after that call has returned. The tree is part of the given reduction; the
space bound below accounts for live local frames, not for an explicit copy of this tree.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 8 exercises, Exercise 9, p. 167,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This finite model represents the
exercise's adaptive oracle stage. -/
inductive Body (I : Type*) where | out (v : Bool) | ask (q : I) (lo hi : Body I)

/-- **Evaluate a local body, recording peak child-call space.**
The oracle supplies both the answer and its space use. The first query finishes before the
continuation starts, so their storage costs combine by maximum. The caller's own frame is
charged separately and remains live throughout both stages.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 8 exercises, Exercise 9, p. 167,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the depth-first space
convention in the downward simulation. -/
def localRun {I : Type*} (oracle : I → Bool × Nat) : Body I → Bool × Nat
  | .out b => (b,0)
  | .ask q l r => let (b,h) := oracle q
                  let z := if b then localRun oracle r else localRun oracle l
                  (z.1,max h z.2)

/-- **Unroll the same reduction recursively up to a frame budget.**
A zero remaining frame count returns a dummy result. With positive fuel, use the local
body for this input and answer its queries by the smaller-fuel evaluator, adding only the
current frame's charge to the peak nested charge.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 8 exercises, Exercise 9, p. 167,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is a bounded implementation of
recursive downward queries for the exercise. -/
def execute {I : Type*} (dir : I → Body I) (frame : I → Nat) : Nat → I → Bool × Nat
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
def guarded {I : Type*} (p : I → Prop) : Body I → Prop
  | .out _ => True
  | .ask q l r => p q ∧ guarded p l ∧ guarded p r

private theorem replace {I : Type*} (L : I → Bool) (o : I → Bool × Nat) (b : Body I) (k : Nat)
    (h : guarded (fun q => (o q).1 = L q ∧ (o q).2 ≤ k) b) :
    (localRun o b).1=(localRun (fun q => (L q, 0)) b).1 ∧ (localRun o b).2 ≤ k := by
  induction b with
  | out => simp [localRun]
  | ask q l r il ir =>
    obtain ⟨⟨v,c⟩,hl,hr⟩ := h; have a := il hl; have b := ir hr
    cases e : L q <;> simp_all [localRun]

/-- **Descending queries give the right decision with additive peak space over the ranks.**
Assume an input of rank $j$ needs at most $w(j)$ local storage, makes only queries of lower
rank and returns the right answer when served by the true language. Any fuel strictly above
its rank suffices. Its computed peak is at most the sum of the rank charges through $j$,
even if the body queries many smaller inputs sequentially. Taking polynomial rank charges
and input length as rank gives the space accounting, not a uniform machine implementation.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 8 exercises, Exercise 9, p. 167,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise requests a
polynomial-space simulation. Here the correctness and peak bound are proved under explicit
local-frame assumptions. -/
theorem simulation {I : Type*} (rank frame : I → Nat) (w : Nat → Nat) (dir : I → Body I)
    (L : I → Bool) (space : ∀ x, frame x ≤ w (rank x))
    (smaller : ∀ x, guarded (fun q => rank q < rank x) (dir x))
    (valid : ∀ x, (localRun (fun q => (L q, 0)) (dir x)).1 = L x) (fuel : Nat) (x : I)
    (enough : rank x < fuel) :
    (execute dir frame fuel x).1 = L x ∧ (execute dir frame fuel x).2 ≤
      ∑ j ∈ Finset.range (rank x+1), w j := by
  have mono {p q : I → Prop} (h : ∀ i, p i → q i) (b : Body I) (g : guarded p b) : guarded q b := by
    induction b with | out => trivial | ask i l r il ir => exact ⟨h i g.1,il g.2.1,ir g.2.2⟩
  induction fuel generalizing x with
  | zero => omega
  | succ n ih =>
    have fix := replace L (execute dir frame n) (dir x) (∑ j ∈ Finset.range (rank x), w j) (by
      apply mono _ _ (smaller x); intro i h; obtain ⟨v,c⟩ := ih i (by omega); refine ⟨v,c.trans ?_⟩
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
    simp only [execute,Finset.sum_range_succ]
    exact ⟨fix.1.trans (valid x),by have := space x; omega⟩

end DescendOracle
