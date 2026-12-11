# Priority Queue Spec

The mergeable priority-queue specification in nine-property form,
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
and is not one of those nine properties.
