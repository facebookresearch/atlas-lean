# Largest Induced Path Size

The size of a largest induced path of $G$, as a natural number.

A subset $s \subseteq V(G)$ is an *induced path* when the induced subgraph
`G.induce s` is a tree in which every vertex has degree at most $2$
(equivalently: a tree that is itself a path graph). We define
`largestInducedPathSize G` as the supremum in `ℕ` of `s.card` over all such finite subsets
`s`. A single vertex is an induced path, so the sizes form a nonempty set when `G` has a
vertex, and the value is their maximum when they are bounded, as on a finite vertex type.
Lean's `sSup` on `ℕ` gives `0` when they are unbounded and when `G` has no vertices.

Formal Conjectures' `SimpleGraph.path` (in
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/VertexDistance.lean`) is documented
as the same quantity, the number of vertices of a largest induced path.
