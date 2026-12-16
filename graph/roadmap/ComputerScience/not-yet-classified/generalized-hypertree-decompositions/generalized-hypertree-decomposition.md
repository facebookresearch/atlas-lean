# Generalized Hypertree Decomposition

A generalized hypertree decomposition of a hypergraph `H` using a finite tree. The structure
does not require `H.vertexSet` to be finite. It has a vertex bag `χ(s) ⊆ V(H)` at every tree node,
and a finite set `λ(s) ⊆ E(H)` of hyperedges at every node. Every hyperedge lies in a bag, the
nodes whose bags contain a fixed vertex are preconnected, and each bag is contained in the union of
the hyperedges in its label.

`Preconnected` expresses the source's running-intersection condition and lets a vertex that occurs
in no bag satisfy it vacuously. The tree itself is nonempty because it is a `SimpleGraph.IsTree`.
There is no root and no special condition: omitting that extra condition is what makes the
decomposition generalized.

## Sources

- Arenas, Barceló, Libkin, Martens and Pieris, *Database Theory: Querying Data* (2022), Definition 22.1, pp. 183–184.
