# Skew Amortized

The rose-tree amortized structure for skew heaps over a linearly
ordered type. Its operations are `PQOp α` with arity `pqArity`
(`empty` 0, insertion and root deletion 1, merge 2); execution,
cost, and bound are the totalized `skewExec`, `skewCost`, and `skewU`;
the invariant is `True` for every tree, not heap order; and the
potential is `fun t => (Phi t : ℝ)`. On arity-matching arguments the
costs are `1` for empty, `T_insert a t + 1` for insertion,
`T_delMin t + 1` for root deletion, and `T_merge t1 t2` for merge,
with the logarithmic bounds stated by `skewU`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`.)
