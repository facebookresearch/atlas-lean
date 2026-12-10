/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Skew_Heap/Skew_Heap.thy` (Archive of Formal Proofs, entry `Skew Heap`, https://isa-afp.org/entries/Skew_Heap.html):
Copyright (c) 2014 Tobias Nipkow. All rights reserved.
Licensed under the BSD License.
Authors: Tobias Nipkow
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SkewHeap.Basic
public import Mathlib.Data.Multiset.Basic
import Mathlib.Tactic

/-!
# The priority-queue ADTs

Abstract priority-queue and mergeable-priority-queue structures, and
proofs that skew heaps satisfy them. The minimum operation is
`Option`-valued. In the abstract structure, the deletion and minimum
clauses assume both the invariant and a nonempty abstraction
multiset; they do not specify the minimum operation on an empty or
non-invariant queue. Deletion is stated additively as
`mset (delMin q) + {m} = mset q`, so exactly one occurrence of the
returned minimum is removed. The concrete skew-heap empty queue is
`leaf`, whose minimum operation returns `none`.

References: T. Nipkow (ed.), *Functional Data Structures and
Algorithms: A Proof Assistant Approach*, ACM Books, 2025, §14.1,
Figures 14.1–14.2, and Chapter 22; T. Nipkow, "Skew Heap", Archive
of Formal Proofs (2014, BSD), `thys/Skew_Heap/Skew_Heap.thy`
(https://isa-afp.org/entries/Skew_Heap.html). Names follow the
terminology of the cited sources where that aids traceability.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean
namespace SkewHeap

variable {α : Type u} [LinearOrder α]


/- ## ADT `Priority_Queue` / `Priority_Queue_Merge` (book §14.1, Figs. 14.1–14.2) -/

/-- An abstract priority queue with queue type `Q` and linearly
ordered label type `α`, in a common universe. Its data are `empty`,
`insert`, `delMin`, `getMin : Q → Option α`, an abstraction
`mset : Q → Multiset α`, and an invariant `invar`. Its clauses say
that `mset empty = 0` and `invar empty`; that if `invar q`, then
`mset (insert x q) = mset q + {x}` and insertion preserves the
invariant; and that if `invar q` and `mset q ≠ 0`, then deletion
preserves the invariant, there is an `m` with `getMin q = some m` and
`mset (delMin q) + {m} = mset q`, and there is an `m` with
`getMin q = some m`, `m ∈ mset q`, and `m ≤ x` for every
`x ∈ mset q`. The structure does not specify `getMin` or `delMin`
when the abstraction is empty or the invariant fails.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
§14.1, Figure 14.1, with the minimum made `Option`-valued and
deletion stated additively.) -/
structure PriorityQueue (Q : Type u) (α : Type u) [LinearOrder α] where
  empty : Q
  insert : α → Q → Q
  delMin : Q → Q
  getMin : Q → Option α
  mset : Q → Multiset α
  invar : Q → Prop
  mset_empty : mset empty = 0
  invar_empty : invar empty
  mset_insert : ∀ {x q}, invar q → mset (insert x q) = mset q + {x}
  invar_insert : ∀ {x q}, invar q → invar (insert x q)
  mset_delMin : ∀ {q}, invar q → mset q ≠ 0 →
    ∃ m, getMin q = some m ∧ mset (delMin q) + {m} = mset q
  invar_delMin : ∀ {q}, invar q → mset q ≠ 0 → invar (delMin q)
  getMin_spec : ∀ {q}, invar q → mset q ≠ 0 →
    ∃ m, getMin q = some m ∧ m ∈ mset q ∧ ∀ x ∈ mset q, m ≤ x

/-- An abstract mergeable priority queue: a
`toPQ : PriorityQueue Q α`, a binary `merge`, and proofs that
whenever `toPQ.invar q1` and `toPQ.invar q2`,
`toPQ.mset (merge q1 q2) = toPQ.mset q1 + toPQ.mset q2` and
`toPQ.invar (merge q1 q2)`. No merge clause is stated for
non-invariant inputs. (T. Nipkow (ed.), *Functional Data Structures
and Algorithms*, 2025, §14.1, Figure 14.2.) -/
structure PriorityQueueMerge (Q : Type u) (α : Type u) [LinearOrder α] where
  toPQ : PriorityQueue Q α
  merge : Q → Q → Q
  mset_merge : ∀ {q1 q2}, toPQ.invar q1 → toPQ.invar q2 →
    toPQ.mset (merge q1 q2) = toPQ.mset q1 + toPQ.mset q2
  invar_merge : ∀ {q1 q2}, toPQ.invar q1 → toPQ.invar q2 →
    toPQ.invar (merge q1 q2)

/-- The skew-heap priority queue over a linearly ordered type. Its
empty queue is `.leaf`; its operations are `insert`, `delMin`, and
the root-inspection `getMin`; its abstraction is `toMultiset`; and
its invariant is `heap`. In particular, the concrete empty queue's
`getMin` is `none`, while the abstract deletion and minimum clauses
apply only to heap-ordered trees with nonempty multiset.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
§14.1 and Chapter 22.) -/
def skewPQ : PriorityQueue (Tree α) α where
  empty := .leaf
  insert := insert
  delMin := delMin
  getMin := getMin
  mset := toMultiset
  invar := heap
  mset_empty := toMultiset_leaf
  invar_empty := heap_leaf
  mset_insert := fun {x q} _ => by rw [mset_insert]; exact add_comm _ _
  invar_insert := fun {x q} h => heap_insert x h
  mset_delMin := fun {q} _ hne => by
    cases q with
    | leaf => simp [toMultiset_leaf] at hne
    | node l a r => exact ⟨a, rfl, mset_delMin_add l a r⟩
  invar_delMin := fun {q} h _ => heap_delMin h
  getMin_spec := fun {q} h hne => by
    cases q with
    | leaf => simp [toMultiset_leaf] at hne
    | node l a r =>
      refine ⟨a, rfl, ?_, ?_⟩
      · simp [toMultiset_node]
      · intro x hx
        exact heap_all_ge_mset h x hx

/-- The skew-heap mergeable priority queue: its underlying priority
queue is `skewPQ`, its operation is skew `merge`, and its two proof
fields are the multiset and heap-preservation properties required
for heap-ordered inputs. (T. Nipkow (ed.), *Functional Data
Structures and Algorithms*, 2025, §14.1 and Chapter 22;
T. Nipkow, "Skew Heap", AFP 2014, `Skew_Heap.thy`.) -/
def skewPQMerge : PriorityQueueMerge (Tree α) α where
  toPQ := skewPQ
  merge := merge
  mset_merge := fun {_q1 _q2} _ _ => mset_merge _q1 _q2
  invar_merge := fun {_q1 _q2} h1 h2 => heap_merge h1 h2


end SkewHeap

end Cslib.Algorithms.Lean
