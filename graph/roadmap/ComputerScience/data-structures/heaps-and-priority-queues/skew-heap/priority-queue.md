# Priority Queue

An abstract priority queue with queue type `Q` and linearly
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
deletion stated additively.)
