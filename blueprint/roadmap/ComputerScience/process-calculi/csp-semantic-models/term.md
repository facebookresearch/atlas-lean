# Term

Extended CSP syntax. `var` uses de Bruijn indices for process identifiers.
In `prefix A k`, `A = comms(e)` and `k a = subs(a, e, P)`: the event-bound
identifiers are represented by a functional continuation after their substitution.
`choice I h P` represents the nonempty set of branches `Set.range P`.
`Term.setChoice` accepts any nonempty set of existing terms, lifting the syntax
universe to hold its index type. No finite branching assumption is made.
