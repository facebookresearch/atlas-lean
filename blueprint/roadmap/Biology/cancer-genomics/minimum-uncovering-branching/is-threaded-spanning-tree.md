# Is Threaded Spanning Tree

`T` is a **threaded spanning tree** of the multi-state ancestry graph `G_F`
(Definition 3), each edge `v_π(x) → v(x)` of `T` carrying the label `(D_π(x), D_x)` of the
descendant sets that `T` determines: (1) each such labelled edge is an edge of `G_F`, that is
`(D_π(x), D_x)` is a valid descendant set pair for the pairs of its endpoints (an edge out of
the root counts as leaving `v(c,0)`, `c` the character of `x`, with label `{0, …, k - 1}`); and
(2) for every character `c` and states `i, j`, `D_(c,j) ⊆ D_(c,i)` iff `(c, i) ≺_T (c, j)`. The
condition that adjacent edges agree on the descendant set of their common vertex holds because
each vertex carries one set. The tree spans `G_F`, as both have the vertex set `Vertex C k`.

Clause (2) fixes the edge labels to the descendant sets of `T` itself, so it holds for every
`T` (`vSet_subset_iff`). It does not allow freely chosen labels: for labels chosen freely among
valid descendant set pairs, with the multi-state sum condition read on those labels, the
converse of Theorem 2 fails, as a tree can satisfy (1), (2) and that condition without
generating `F`.

## Sources

- arXiv:1604.02605, Section 3.2, Definition 3.
