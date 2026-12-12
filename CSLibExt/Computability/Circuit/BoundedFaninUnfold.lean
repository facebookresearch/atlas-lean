/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Unfolding shared layers along input paths -/

@[expose] public section
namespace PathUnfold

/-- **Unbounded conjunction or disjunction on a list of earlier wire indices.**
The flag selects conjunction when true. Inputs may be repeated, and an empty input list
has the usual constant meaning: true for conjunction and false for disjunction.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 13 exercises, Exercise 2, p. 252,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is a layered circuit basis for the
exercise, with input literals supplied externally. -/
structure Gate where
  meet : Bool
  args : List Nat
  deriving DecidableEq, Repr

/-- **A fanout-one formula as a tree of gate occurrences.**
Leaves name input wires; every internal node stores its own list of child occurrences.
An identical child needed twice appears in two list positions rather than through a shared
reference. Gates with empty lists are permitted.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 13 exercises, Exercise 2, p. 252,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The tree representation enforces the
exercise's fanout requirement by construction. -/
inductive Tree where | input (i : Nat) | gate (meet : Bool) (children : List Tree)
  deriving Repr, Inhabited

private abbrev op (m : Bool) (xs : List Bool) := if m then xs.all id else xs.any id

/-- **Evaluate, count occurrences and measure nesting depth.**
For an input assignment, each leaf has size one and depth zero. Each internal occurrence
contributes one to the size and one plus the maximum child depth to depth, with an empty
maximum of zero. All children are counted even when a short-circuit evaluator could skip some.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 13 exercises, Exercise 2, p. 252,
<https://theory.cs.princeton.edu/complexity/book.pdf>. These structural measures give the
finite size and depth accounting here. -/
@[no_expose] def stats (f : Nat → Bool) : Tree → Bool × Nat × Nat
  | .input i => (f i,1,0)
  | .gate m ts =>
    let ss := ts.attach.map fun t => stats f t.val
    (op m (ss.map Prod.fst),1+(ss.map (·.2.1)).sum,1+(ss.map (·.2.2)).foldl max 0)
termination_by t => sizeOf t
decreasing_by have h := List.sizeOf_lt_of_mem t.property; simp_wf; omega

/-- **Unfold a requested output through a sequence of shared layers.**
A layer is an indexed family of gates; only the finite lists requested from the output are
traversed. Layers are listed from output toward input. The empty network names an input.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 13 exercises, Exercise 2, p. 252,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This expansion supplies the fanout-one
formula for the layered version of the exercise. -/
def unfoldAt : List (Nat → Gate) → Nat → Tree
  | [],i => .input i
  | L::Ls,i => .gate (L i).meet ((L i).args.map (unfoldAt Ls))

/-- **Evaluate the shared circuit without expanding paths.**
A gate takes the conjunction or disjunction of the indicated preceding values.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 13 exercises, Exercise 2, p. 252,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the reference circuit
semantics. -/
@[no_expose] def eval (f : Nat → Bool) : List (Nat → Gate) → Nat → Bool
  | [],i => f i
  | L::Ls,i => op (L i).meet ((L i).args.map (eval f Ls))
/-- **Maximum occurrences in a complete bounded-branching tree.**
Start with one leaf; a new level adds a root above at most the given number of subtrees.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 13 exercises, Exercise 2, p. 252,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The recurrence supplies the size
accounting for the exercise. -/
def budget (b : Nat) : Nat → Nat | 0 => 1 | h+1 => 1+b*budget b h

/-- **Expansion preserves the output and bounds occurrences by the branching recurrence.**
If every gate used in the layered network has fan-in at most $b$, unfolding any output
returns the same bit and has depth at most the number of layers. Its occurrence count is
bounded by $1+b+\cdots+b^d$ for $d$ layers (here the sum is given by its recurrence).
The estimate does not require distinct inputs or bounded fanout. For fixed depth and
polynomially bounded fan-in this is again polynomial size.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 13 exercises, Exercise 2, p. 252,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise asks for a same-depth
bounded-size fanout-one circuit. The exact branching majorant here counts input leaves as well
as internal gates. -/
theorem unfolding (f : Nat → Bool) (Ls : List (Nat → Gate)) (i b : Nat)
    (bound : ∀ L ∈ Ls, ∀ j, (L j).args.length ≤ b) :
    let z := stats f (unfoldAt Ls i)
    z.1 = eval f Ls i ∧ z.2.1 ≤ budget b Ls.length ∧ z.2.2 ≤ Ls.length := by
  have sumBound (l : List Nat) (u : Nat) (h : ∀ k ∈ l, k ≤ u) : l.sum ≤ l.length*u := by
    induction l with
    | nil => simp
    | cons a l ih => have p := h a (by simp); have q := ih (fun k hk => h k (by simp [hk]))
                     simp only [List.sum_cons,List.length_cons,Nat.succ_mul]; omega
  have maxBound (l : List Nat) (u a : Nat) (ha : a ≤ u) (h : ∀ k ∈ l, k ≤ u) :
      l.foldl max a ≤ u := by
    induction l generalizing a with
    | nil => exact ha
    | cons x l ih => exact ih _ (max_le ha (h x (by simp))) (fun k hk => h k (by simp [hk]))
  induction Ls generalizing i with
  | nil => simp [unfoldAt,stats,eval,budget]
  | cons L Ls ih =>
    have recIH := fun j => ih j (fun K hk => bound K (by simp [hk]))
    let args := (L i).args
    let ss := args.map (fun j => stats f (unfoldAt Ls j))
    have truth : ss.map Prod.fst = args.map (eval f Ls) := by
      simp only [ss,List.map_map]; apply List.map_congr_left; intro j _; exact (recIH j).1
    have len := sumBound (ss.map (·.2.1)) (budget b Ls.length) (by
      intro k hk; simp only [ss,List.mem_map,exists_exists_and_eq_and] at hk
      obtain ⟨j,_,rfl⟩ := hk; exact (recIH j).2.1)
    have dep := maxBound (ss.map (·.2.2)) Ls.length 0 (Nat.zero_le _) (by
      intro k hk; simp only [ss,List.mem_map,exists_exists_and_eq_and] at hk
      obtain ⟨j,_,rfl⟩ := hk; exact (recIH j).2.2)
    simp only [ss,List.length_map] at len
    have mul := Nat.mul_le_mul_right (budget b Ls.length) (bound L (by simp) i)
    have view : stats f (unfoldAt (L::Ls) i) =
        (op (L i).meet (ss.map Prod.fst),1+(ss.map (·.2.1)).sum,
          1+(ss.map (·.2.2)).foldl max 0) := by
      simp [unfoldAt,stats,ss,args,List.map_map,Function.comp_def]
    rw [view]; change op _ _ = op _ _ ∧ _ ∧ _
    refine ⟨congrArg _ truth,?_,?_⟩
    · change 1+_ ≤ 1+b*budget b _; change args.length *_ ≤ _ at mul
      exact Nat.add_le_add_left (len.trans mul) 1
    · change 1+_ ≤ Ls.length+1; omega

end PathUnfold
