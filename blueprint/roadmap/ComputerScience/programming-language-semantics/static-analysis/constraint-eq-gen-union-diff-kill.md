# Gen and kill form of the constraints

For every node `v`, the right-hand side of the
constraint of `v` is the transfer function `ℓ ↦ gen[v] ∪ (ℓ \ kill[v])` applied to `JOIN(v)`,
matching the equations `in[v] = ⋃ out[w]` over the predecessors `w` of `v` and
`out[v] = gen[v] ∪ (in[v] - kill[v])`. (Møller and Schwartzbach, *Static Program Analysis*,
Section 5.7; Myers, *Reaching definitions and SSA*.)
