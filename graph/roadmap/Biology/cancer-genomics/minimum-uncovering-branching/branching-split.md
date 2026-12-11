# Branching Split

The **`B`-split** `M^B` of a binary matrix `M` with finitely many rows and columns, for a
digraph `B` on the vertices of the containment digraph `D_M`, in the source a branching of `D_M`
(Hujdurović, Husić, Milanič, Rizzi and Tomescu 2018, Definition 2.2): its rows are indexed by the
`B`-uncovered pairs `(r, v)`, and its entry in row `(r, v)` and column `j` is `true` exactly when
the support of column `j` is reachable from `v` along the arcs of `B`, `v` itself included. Row
`(r, v)` is meant as a split row of row `r` of `M`: for `B ≤ D_M`, `M^B` is a row split of `M`
along `(r, v) ↦ r` (`branchingSplit_isRowSplit`).
