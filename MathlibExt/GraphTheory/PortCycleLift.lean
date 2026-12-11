/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Reachability after splitting a vertex into a row of ports -/

@[expose] public section
namespace PortCycle
open Relation

/-- **Port states above the vertices.**
For each vertex $v$ provide $d(v)+1$ cyclic ports. The added one ensures a nonempty row,
including a stand-in port for an isolated vertex. The endpoints of a link name both
vertices and their specific ports; a reachability claim does not count link multiplicities.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §16.5, opening of the proof discussion of Theorem 16.34, p. 303,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The nonempty port rows implement the
vertex splitting used before the walk construction. -/
abbrev Port {V : Type*} (d : V → Nat) := (v : V) × Fin (d v + 1)

/-- **Transitions on port states.**
One step crosses a specified external link or moves between consecutive ports in either
direction around the current row. Loops and rows of a single port are allowed. A symmetric
external link relation gives undirected reachability; the theorem does not require symmetry.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §16.5, opening of the proof discussion of Theorem 16.34, p. 303,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source keeps incident edges
attached to individual vertices of the replacement cycle. -/
inductive Step {V : Type*} {d : V → Nat} (link : Port d → Port d → Prop) : Port d → Port d → Prop
  | cross (x y) : link x y → Step link x y
  | forward (v) (i : Fin (d v + 1)) : Step link ⟨v,i⟩ ⟨v,finRotate _ i⟩
  | backward (v) (i : Fin (d v + 1)) : Step link ⟨v,finRotate _ i⟩ ⟨v,i⟩

/-- **Project links to a vertex relation.**
Two original vertices are adjacent if at least one port at the first has an external link
to a port at the second. Internal cycle moves do not add original edges.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §16.5, opening of the proof discussion of Theorem 16.34, p. 303,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This reads the original graph back from
the edge attachment data. -/
def edge {V : Type*} {d : V → Nat} (link : Port d → Port d → Prop) (v w : V) : Prop :=
  ∃ (i : Fin (d v + 1)) (j : Fin (d w + 1)), link ⟨v,i⟩ ⟨w,j⟩

private theorem circulate {V : Type*} {d : V → Nat} (link : Port d → Port d → Prop)
    (v : V) (i j : Fin (d v + 1)) : ReflTransGen (Step link) ⟨v,i⟩ ⟨v,j⟩ := by
  have walk (k : Nat) : ReflTransGen (Step link) ⟨v,i⟩ ⟨v,(finRotate (d v + 1))^[k] i⟩ := by
    induction k with
    | zero => exact .refl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.tail (.forward _ _)
  have e : (finRotate (d v + 1))^[(j-i).val] i = j := by
    rw [←finCycle_eq_finRotate_iterate (k := j-i),finCycle_apply]; abel
  simpa only [e] using walk (j-i).val

/-- **Splitting vertices into cycles preserves and reflects reachability.**
For arbitrary port choices $i$ at $v$ and $j$ at $w$, a path of port steps from $(v,i)$ to
$(w,j)$ exists exactly when the original relation has a path from $v$ to $w$. A path may
have length zero. This holds for nonempty port rows of different sizes. It proves a
connectivity invariant, not a time or space bound for generating the transformed graph.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §16.5, opening of the proof discussion of Theorem 16.34, p. 303,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This proves the reachability step in
the indicated transformation. -/
theorem reach_iff {V : Type*} {d : V → Nat} (link : Port d → Port d → Prop) (x y : Port d) :
    ReflTransGen (Step link) x y ↔ ReflTransGen (edge link) x.1 y.1 := by
  constructor
  · intro path; induction path with
    | refl => exact .refl
    | tail _ step ih => cases step with
      | cross p q h => exact ih.tail ⟨_,_,h⟩
      | forward v i => exact ih
      | backward v i => exact ih
  · obtain ⟨v,i⟩ := x; obtain ⟨w,j⟩ := y
    change ReflTransGen (edge link) v w → ReflTransGen (Step link) ⟨v,i⟩ ⟨w,j⟩
    intro path; induction path with
    | refl => exact circulate link _ _ _
    | tail _ e ih =>
      obtain ⟨a,b,h⟩ := e
      exact ((ih a).tail (.cross _ _ h)).trans (circulate link _ b j)

end PortCycle
