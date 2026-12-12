/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-! # Reading a two-dimensional tape from its movement history -/

@[expose] public section
namespace GridLog

/-- **A grid-head movement by one cell or no movement at all.**
Each recorded step writes at the old head before moving. Positions are pairs of integers
and the origin is the starting head. Records contain the movement but no absolute address.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 11, p. 33,
<https://theory.cs.princeton.edu/complexity/book.pdf>. These are the local grid motions for
the tape simulation exercise. -/
inductive Dir where | east | west | north | south | stay deriving DecidableEq, Repr

/-- **The coordinate increment of a grid instruction.**
The two components are horizontal and vertical displacement respectively. Reverse scanning
uses the forward increment to express a query relative to the immediately preceding head.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 11, p. 33,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This fixes the coordinate convention
for the relative-history simulation. -/
def step : Dir → Int × Int
  | .east => (1,0) | .west => (-1,0) | .north => (0,1) | .south => (0,-1) | .stay => (0,0)

/-- **The position and full array obtained by executing writes on the plane.**
History is most recent first. The oldest suffix runs before the next record writes at its
current head and moves. The initial tape need not be blank and overwritten symbols may repeat.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 11, p. 33,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This gives direct tape semantics for
comparing the history reader. -/
def plane {A : Type*} (initial : Int × Int → A) : List (A × Dir) → (Int × Int) × (Int × Int → A)
  | [] => (0,initial)
  | (a,d)::h => let (p,T) := plane initial h; (p+step d,Function.update T p a)

/-- **Scan backwards until the running displacement first reaches the written cell.**
Start with an offset relative to the current head. The first zero offset after adding a
record's movement identifies the most recent write to the requested cell. Exhaustion means
that the result is read from the initial tape. Also return the number of records inspected.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 11, p. 33,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise poses a quadratic
simulation. This supplies an address-free lookup. -/
def scan {A : Type*} (initial : Int × Int → A) : List (A × Dir) → Int × Int → A × Nat
  | [],o => (initial o,0)
  | (a,d)::h,o =>
    let v := step d+o
    if v=0 then (a,1) else let (b,k) := scan initial h v; (b,k+1)

/-- **Every relative read agrees with the direct grid, and repeated scans have quadratic cost.**
A history of $t$ writes needs at most $t$ record inspections for any one query. Reading at
the head just before each write costs at most $t(t-1)/2$ record inspections in total.
This charges only comparisons with log records; it is not a bound for encoding an arbitrary
initial plane or a uniform evaluator for every grid machine.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 11, p. 33,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The backward displacement invariant and
precise record budget are provided here. -/
theorem valid {A : Type*} (initial : Int × Int → A) (h : List (A × Dir)) :
    (∀ o, (scan initial h o).1=(plane initial h).2 ((plane initial h).1+o) ∧
      (scan initial h o).2 ≤ h.length) ∧
    2*((List.range h.length).map (fun i => (scan initial (h.drop (i+1)) 0).2)).sum ≤
      h.length*(h.length-1) := by
  have query (l : List (A × Dir)) (o : Int × Int) :
      (scan initial l o).1=(plane initial l).2 ((plane initial l).1+o) ∧
      (scan initial l o).2 ≤ l.length := by
    induction l generalizing o with
    | nil => simp [scan,plane]
    | cons p l ih =>
      obtain ⟨a,d⟩ := p; have prior := ih (step d+o)
      by_cases e : step d+o=0
      · simp [plane,scan,e,add_assoc]
      · have ne : (plane initial l).1+(step d+o) ≠ (plane initial l).1 := by simpa using e
        simpa [plane,scan,e,add_assoc,Function.update_of_ne ne] using prior
  refine ⟨query h,?_⟩
  have total (l : List (A × Dir)) :
      2*((List.range l.length).map (fun i => (scan initial (l.drop (i+1)) 0).2)).sum ≤
      l.length*(l.length-1) := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.length_cons,List.range_succ_eq_map]; simp only [List.map_cons,List.sum_cons,
        List.drop_succ_cons,List.map_map,Function.comp_def]
      have q := (query l 0).2; cases len : l.length with
      | zero => simp [len] at *; omega
      | succ k => simp [len] at ih q ⊢; nlinarith
  exact total h

end GridLog
