# Priority Queue Merge Spec

The mergeable priority-queue specification in locale form.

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
`mset q ≠ 0`, is derived here and is not a clause of that locale.
