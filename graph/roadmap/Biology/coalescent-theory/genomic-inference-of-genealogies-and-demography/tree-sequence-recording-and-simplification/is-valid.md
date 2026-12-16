# Valid tree sequence tables

Tree sequence tables are valid (Kelleher, Thornton, Ashander
and Ralph 2018, section "Validity of a set of tables") when (1) parents are older than children:
`τ(c) < τ(p)` for every edge `(ℓ, r, p, c)`, where `τ(u)` is the birth time of node `u`; and
(2) for each node `c`, the intervals `[ℓ, r)` of the edges with child `c`, one for each such row of
the edge table, are pairwise disjoint.
