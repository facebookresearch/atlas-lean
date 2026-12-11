# Tree decomposition of a hypergraph

A tree decomposition `(T, χ)` of a hypergraph on the
positions `Fin n` with hyperedges `H` consists of a finite forest `T`, given by its nodes `Fin m`
and parent pointers (`parent t = none` at a root; the nodes are numbered so that every parent comes
after its children), and a bag `χ(t) ⊆ Fin n` at every node, such that every position lies in some
bag, the nodes whose bags contain a position `x` form a subtree of `T` (stated with the parent
pointers: exactly one of them has no parent whose bag contains `x`), and every hyperedge lies in
some bag.

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, Definition 1.
