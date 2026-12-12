/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Reading an implicit neighbor list from a matrix row -/

@[expose] public section
namespace NeighborSlot

/-- **Scan for a zero-based slot among the true entries of a matrix row.**
The first remaining column has index $j$. Each true entry either supplies the sought label
or decreases the remaining rank. Labels start at one, reserving zero for padding. The
second output counts inspected matrix entries and stops as soon as the answer is known.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 6 exercises, Exercise 7, p. 114,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This scan realizes a single field of
the padded list proposed in the exercise. -/
def scan : Nat → Nat → List Bool → Nat × Nat
  | _,_,[] => (0,0)
  | j,k,false::w => let z := scan (j+1) k w; (z.1,z.2+1)
  | j,0,true::_ => (j+1,1)
  | j,k+1,true::w => let z := scan (j+1) k w; (z.1,z.2+1)

private def labels : Nat → List Bool → List Nat
  | _,[] => []
  | j,b::w => if b then (j+1)::labels (j+1) w else labels (j+1) w

private theorem lookup (w : List Bool) (j k : Nat) :
    (scan j k w).1 = (labels j w)[k]?.getD 0 ∧ (scan j k w).2 ≤ w.length ∧
    (scan j k w).1 ≤ j+w.length := by
  induction w generalizing j k with
  | nil => simp [labels,scan]
  | cons b w ih => cases b with
    | false => obtain ⟨a,b,c⟩ := ih (j+1) k; simp [scan,labels,a]; omega
    | true => cases k with
      | zero => simp [scan,labels]
      | succ k => obtain ⟨a,b,c⟩ := ih (j+1) k; simp [scan,labels,a]; omega

private theorem material (w : List Bool) (j : Nat) : labels j w =
    (w.zipIdx j).filterMap (fun (b,i) => if b then some (i+1) else none) := by
  induction w generalizing j with
  | nil => rfl
  | cons b w ih => cases b <;> simp [labels,List.zipIdx_cons,ih]

/-- **One requested output bit without constructing the adjacency list.**
For a row of width $n$, slot $k$ and bit offset $h$, extracting bit $h$ of the scanned
answer agrees with extracting it from the sorted one-based neighbor labels, padded by zero.
At most $n$ entries are inspected and the label is at most $n$. Thus column position,
remaining rank (for $k<n$) and output label fit in counters ranging from zero to $n$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 6 exercises, Exercise 7, p. 114,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This proves the row-probe and
bounded-label properties for the implicit output, not a separate implementation of random
access on a Turing tape. -/
theorem field (row : List Bool) (k h : Nat) :
    let ns := row.zipIdx.filterMap (fun (b,i) => if b then some (i+1) else none)
    let z := scan 0 k row
    z.1.testBit h = (ns[k]?.getD 0).testBit h ∧ z.2 ≤ row.length ∧ z.1 ≤ row.length := by
  obtain ⟨v,c,b⟩ := lookup row 0 k
  rw [material] at v; exact ⟨congrArg (·.testBit h) v,c,by simpa using b⟩

end NeighborSlot
