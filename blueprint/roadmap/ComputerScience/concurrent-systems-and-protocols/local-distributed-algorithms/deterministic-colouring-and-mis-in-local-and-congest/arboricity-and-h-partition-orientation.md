# Arboricity and h partition orientation

For a finite connected simple graph with distinct identifiers bounded by `n ^ c`,
its arboricity is the minimum number of forests covering its edges. For `n ≥ 2`, it equals
Nash–Williams' maximum ceiling density; taking induced subgraphs suffices, since every subgraph
on a given vertex set has at most the induced subgraph's edges. For `n = 1`, arboricity is zero.
An H-partition of degree bound `A ≥ 1` yields an acyclic orientation of all edges with out-degree
at most `A`, by increasing class index and then identifier. Directed acyclicity means that no
nonempty directed path returns to its starting vertex. The identifier exponent `c` is an explicit
fixed parameter. The customary choice `A = q * arboricity G` with `q > 2` is optional; the result
holds for every H-partition satisfying the stated degree bound.

## Sources

- L. Barenboim and M. Elkin, *Sublogarithmic distributed MIS algorithm for sparse graphs using Nash-Williams decomposition*, Distributed Computing 22 (2010); PODC 2008.
