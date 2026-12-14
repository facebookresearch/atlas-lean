/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Insert

/-!
# Relations linked through a prescribed set of internal vertices

A nonempty walk may be concatenated at any permitted internal vertex. Introducing one
more permitted vertex gives a single Boolean pivot: a connection either already existed
or factors through the new vertex with two old connections. Multiple visits to a pivot
do not require extra terms. No ordering of the internal vertices appears in the relation.
-/

public section
namespace Relation.PivotClosure
variable {V : Type*} {E : V → V → Prop} {S : Finset V} {a b : V}

/-- **Reachability by a nonempty walk with all internal vertices in a specified set.**
An edge needs no internal vertex, and two walks may be joined at a permitted vertex.
Endpoints are not required to belong to the permitted set.

Source: restricted-intermediate-vertex formulation of elimination, defined here. -/
inductive Via (E : V → V → Prop) (S : Finset V) : V → V → Prop where
  /-- **A single original edge** needs no permitted internal position.

Source: base case of restricted reachability. -/
  | edge {a b : V} (e : E a b) : Via E S a b
  /-- **Concatenate two connections at an allowed internal vertex.**

Source: concatenation of walks. -/
  | join {a v b : V} (m : v ∈ S) (left : Via E S a v) (right : Via E S v b) : Via E S a b

/-- **Permitting more internal vertices preserves a connection.**

Source: induction over restricted walk concatenation. -/
theorem Via.mono {T : Finset V} (h : Via E S a b) (sub : S ⊆ T) : Via E T a b := by
  induction h with
  | edge e => exact .edge e
  | join m _ _ ih jh => exact .join (sub m) ih jh

/-- **An undirected restricted connection can be reversed.**

Source: reversing the two parts at each permitted concatenation. -/
theorem Via.flip (sym : ∀ x y, E x y → E y x) (h : Via E S a b) : Via E S b a := by
  induction h with
  | edge e => exact .edge (sym _ _ e)
  | join m _ _ ih jh => exact .join m jh ih

/-- **Without any internal vertices a connection is just an edge.**

Source: inversion of restricted walk concatenation. -/
theorem via_empty : Via E ∅ a b ↔ E a b := by
  constructor
  · intro h; cases h with | edge e => exact e | join m _ _ => simp at m
  · exact Via.edge

/-- **Admitting one more internal vertex gives exactly one pivot.** This establishes
that processing the same eliminated set in different orders gives the same relation,
although the lists of fill edges incident to eliminated vertices need not be the same.

Source: restricted path decomposition at a pivot, proved here. -/
theorem via_insert [DecidableEq V] (v : V) : Via E (insert v S) a b ↔
    Via E S a b ∨ Via E S a v ∧ Via E S v b := by
  constructor
  · intro h; induction h with
    | edge e => exact .inl (.edge e)
    | @join x u y mem _ _ l r =>
      rcases Finset.mem_insert.mp mem with rfl|old
      · exact .inr ⟨l.elim id And.left,r.elim id And.right⟩
      · rcases l with l|⟨xv,vu⟩ <;> rcases r with r|⟨uv,vy⟩
        · exact .inl (.join old l r)
        · exact .inr ⟨.join old l uv,vy⟩
        · exact .inr ⟨xv,.join old vu r⟩
        · exact .inr ⟨xv,vy⟩
  · rintro (h|⟨l,r⟩)
    · exact h.mono (Finset.subset_insert ..)
    · exact .join (Finset.mem_insert_self ..) (l.mono (Finset.subset_insert ..))
        (r.mono (Finset.subset_insert ..))

end Relation.PivotClosure
