# Forward-time recording of tree sequence tables

The tree sequence tables recorded forwards
in time (Kelleher, Thornton, Ashander and Ralph 2018, sections "Recording the pedigree in forwards
time" and "Essential steps in tree sequence recording") are those obtained from tables with no
edges by finitely many steps of two kinds. A birth appends a new node `u`, the next row of the node
table, with birth time `t`, and edges `(ℓ, r, p, u)` with `0 ≤ ℓ < r ≤ L`, one for each segment
`[ℓ, r)` that `u` inherits from a parent `p` among the existing rows, where every parent is born
before `u` (`t < τ(p)`) and the segments are pairwise disjoint. A mutation step appends new sites,
at positions in `[0, L)`, and new mutations, each naming a row of the extended site table and an
existing node.
