# Finite determinacy of a query by views

A finite set `Qs` of conjunctive queries with
constants (the views) finitely determines the query `Q0`, all admissible over the schema `S`,
when any two databases giving the same answer on every view give the same answer on `Q0`:
`∀ D1 D2 : DB, (∀ Q ∈ Qs, answers D1 Q.val = answers D2 Q.val) →
answers D1 Q0.val = answers D2 Q0.val`.

A database assigns a finite set of tuples to each relation name. An admissible query has a nonempty,
schema-typed body and a head consisting of variables that occur in the body.
