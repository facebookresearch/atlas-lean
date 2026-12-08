# Minimizing Dummy Activities Feasible

There is a PERT network with at most `K` dummy activities: events `Fin m`, each the start
`tail i` or the end `head i` of some task, an arc set `A'` that contains the distinct task arcs
`(tail i, head i)`, has at most `|V| + K` arcs, is acyclic, and has a (possibly empty) path from
`head u` to `tail v` exactly when `G` has a nonempty path from `u` to `v`.
