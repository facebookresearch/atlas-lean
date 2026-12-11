/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`HOL-Data_Structures/Priority_Queue_Specs.thy` (Isabelle distribution,
session `HOL-Data_Structures`):
Copyright (c) Tobias Nipkow and Peter Lammich. All rights reserved.
Licensed under the BSD License.
Authors: Tobias Nipkow, Peter Lammich
-/

module

public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Order.Bounds.Defs

/-!
# Priority-queue specifications with merge

`PriorityQueueMergeSpec` and `PriorityQueueSpec` are conjunctions
specifying an abstract mergeable priority queue. The element type
`α : Type u` has a `LinearOrder` instance, and the carrier `S : Type v`
is in an independent universe. The empty queue, operations, invariant,
and multiset abstraction are explicit parameters; `PriorityQueueMergeSpec`
also takes an `isEmpty` predicate. They are not fields of a queue structure
or methods of a queue typeclass.

In both specifications, `getMin : S → Option α`. Nonemptiness is expressed
by `mset q ≠ 0`, where `mset : S → Multiset α` is the supplied abstraction,
not by `q ≠ empty`. The deletion clause is subtractive:
if `invar q`, `mset q ≠ 0`, and `getMin q = some x`, then
`mset (delMin q) = mset q - {x}`, with `{x}` the singleton multiset.
Under the same three premises, `x` satisfies
`IsLeast {y | y ∈ mset q} x`; the set comprehension records which elements
occur in `mset q`, without their multiplicities. A separate definedness
clause says that `invar q` and `mset q ≠ 0` imply
`∃ x, getMin q = some x`. Thus the definedness clause itself imposes no
condition when `invar q` fails or `mset q = 0`.

`PriorityQueueMergeSpec` is the locale form, with 11 conjuncts including
the `isEmpty` clause and definedness. `PriorityQueueSpec` is the
nine-property form with definedness inserted before the two merge clauses,
for 10 conjuncts in all; it has neither an `isEmpty` parameter nor an
`isEmpty` clause. Each declaration's docstring lists its conjuncts in order.

References: the `Priority_Queue_Merge` locale in
`HOL-Data_Structures/Priority_Queue_Specs.thy`, in the Isabelle
distribution, for the locale form; and T. Nipkow (ed.), *Functional Data
Structures and Algorithms*, ACM Books, 2025, Figures 14.1–14.2, for the
nine properties. The `Option`-valued `getMin` makes the absence of a
returned minimum explicit. The definedness clause in each
specification is derived here for that rendering and is not a clause of
either source.
-/

@[expose] public section

set_option autoImplicit false

universe u v

namespace Cslib.Algorithms.Lean

variable {α : Type u}

/-- The mergeable priority-queue specification in locale form.

For `α : Type u` with `[LinearOrder α]`, an independent carrier
`S : Type v`, and parameters in declaration order `empty : S`,
`isEmpty : S → Prop`, `merge : S → S → S`, `insert : α → S → S`,
`delMin : S → S`, `getMin : S → Option α`, `invar : S → Prop`, and
`mset : S → Multiset α`, this `Prop` is the conjunction of the following
11 clauses, in this order:

1. `mset empty = 0`.
2. `∀ q : S, invar q → (isEmpty q ↔ mset q = 0)`.
3. `∀ (x : α) (q : S), invar q → mset (insert x q) = mset q + {x}`.
4. `∀ (q : S) (x : α), invar q → mset q ≠ 0 → getMin q = some x →`
   `mset (delMin q) = mset q - {x}`.
5. `∀ (q : S) (x : α), invar q → mset q ≠ 0 → getMin q = some x →`
   `IsLeast {y | y ∈ mset q} x`; that is, `x ∈ mset q` and `x ≤ y`
   for every `y ∈ mset q`.
6. `∀ q : S, invar q → mset q ≠ 0 → ∃ x, getMin q = some x`.
7. `invar empty`.
8. `∀ (x : α) (q : S), invar q → invar (insert x q)`.
9. `∀ q : S, invar q → mset q ≠ 0 → invar (delMin q)`.
10. `∀ (q1 q2 : S), invar q1 → invar q2 →`
    `mset (merge q1 q2) = mset q1 + mset q2`.
11. `∀ (q1 q2 : S), invar q1 → invar q2 → invar (merge q1 q2)`.

Thus nonemptiness in clauses 4, 5, 6, and 9 is `mset q ≠ 0`, clause 4 is
subtractive, and clause 9 has no premise about `getMin q`.

Reference: clauses 1–5 and 7–11 render the ten assumptions of the
`Priority_Queue_Merge` locale in the Isabelle distribution's
`HOL-Data_Structures/Priority_Queue_Specs.thy`, with `getMin` made
`Option`-valued. Clause 6, definedness of `getMin` under `invar q` and
`mset q ≠ 0`, is derived here and is not a clause of that locale. -/
def PriorityQueueMergeSpec {S : Type v} [LinearOrder α]
    (empty : S) (isEmpty : S → Prop) (merge : S → S → S)
    (insert : α → S → S) (delMin : S → S) (getMin : S → Option α)
    (invar : S → Prop) (mset : S → Multiset α) : Prop :=
  (mset empty = 0) ∧
  (∀ q : S, invar q → (isEmpty q ↔ mset q = 0)) ∧
  (∀ (x : α) (q : S), invar q → mset (insert x q) = mset q + {x}) ∧
  (∀ (q : S) (x : α), invar q → mset q ≠ 0 → getMin q = some x →
    mset (delMin q) = mset q - {x}) ∧
  (∀ (q : S) (x : α), invar q → mset q ≠ 0 → getMin q = some x →
    IsLeast {y | y ∈ mset q} x) ∧
  (∀ q : S, invar q → mset q ≠ 0 → ∃ x, getMin q = some x) ∧
  invar empty ∧
  (∀ (x : α) (q : S), invar q → invar (insert x q)) ∧
  (∀ q : S, invar q → mset q ≠ 0 → invar (delMin q)) ∧
  (∀ (q1 q2 : S), invar q1 → invar q2 →
    mset (merge q1 q2) = mset q1 + mset q2) ∧
  (∀ (q1 q2 : S), invar q1 → invar q2 → invar (merge q1 q2))

/-- The mergeable priority-queue specification in nine-property form,
with a definedness clause for the `Option`-valued minimum operation.

For `α : Type u` with `[LinearOrder α]`, an independent carrier
`S : Type v`, and parameters in declaration order `empty : S`,
`merge : S → S → S`, `insert : α → S → S`, `delMin : S → S`,
`getMin : S → Option α`, `invar : S → Prop`, and
`mset : S → Multiset α`, this `Prop` is the conjunction of the following
10 clauses, in this order. There is no `isEmpty` parameter or clause.

1. `mset empty = 0`.
2. `invar empty`.
3. `∀ (x : α) (q : S), invar q → mset (insert x q) = mset q + {x}`.
4. `∀ (x : α) (q : S), invar q → invar (insert x q)`.
5. `∀ (q : S) (x : α), invar q → mset q ≠ 0 → getMin q = some x →`
   `mset (delMin q) = mset q - {x}`.
6. `∀ q : S, invar q → mset q ≠ 0 → invar (delMin q)`.
7. `∀ (q : S) (x : α), invar q → mset q ≠ 0 → getMin q = some x →`
   `IsLeast {y | y ∈ mset q} x`; that is, `x ∈ mset q` and `x ≤ y`
   for every `y ∈ mset q`.
8. `∀ q : S, invar q → mset q ≠ 0 → ∃ x, getMin q = some x`.
9. `∀ (q1 q2 : S), invar q1 → invar q2 →`
   `mset (merge q1 q2) = mset q1 + mset q2`.
10. `∀ (q1 q2 : S), invar q1 → invar q2 → invar (merge q1 q2)`.

Thus nonemptiness in clauses 5, 6, 7, and 8 is `mset q ≠ 0`, clause 5 is
subtractive, clause 6 has no premise about `getMin q`, and definedness is
clause 8, before the two merge clauses.

Reference: clauses 1–7, 9, and 10 render, in order, the nine properties in
T. Nipkow (ed.), *Functional Data Structures and Algorithms*, ACM Books,
2025, Figures 14.1–14.2, with `getMin` made `Option`-valued. Clause 8,
definedness of `getMin` under `invar q` and `mset q ≠ 0`, is derived here
and is not one of those nine properties. -/
def PriorityQueueSpec {S : Type v} [LinearOrder α]
    (empty : S) (merge : S → S → S)
    (insert : α → S → S) (delMin : S → S) (getMin : S → Option α)
    (invar : S → Prop) (mset : S → Multiset α) : Prop :=
  (mset empty = 0) ∧
  invar empty ∧
  (∀ (x : α) (q : S), invar q → mset (insert x q) = mset q + {x}) ∧
  (∀ (x : α) (q : S), invar q → invar (insert x q)) ∧
  (∀ (q : S) (x : α), invar q → mset q ≠ 0 → getMin q = some x →
    mset (delMin q) = mset q - {x}) ∧
  (∀ q : S, invar q → mset q ≠ 0 → invar (delMin q)) ∧
  (∀ (q : S) (x : α), invar q → mset q ≠ 0 → getMin q = some x →
    IsLeast {y | y ∈ mset q} x) ∧
  (∀ q : S, invar q → mset q ≠ 0 → ∃ x, getMin q = some x) ∧
  (∀ (q1 q2 : S), invar q1 → invar q2 →
    mset (merge q1 q2) = mset q1 + mset q2) ∧
  (∀ (q1 q2 : S), invar q1 → invar q2 → invar (merge q1 q2))


end Cslib.Algorithms.Lean
