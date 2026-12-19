# Spanning arborescences and branchings

Let `G` and `H` be finite directed adjacency graphs
on the same vertex type, with arcs determined by their endpoints. Every arc of `H` must lie in `G`.
With `root = none` (the default), require every vertex to have at most one incoming arc and `H` to
have no directed cycle. Isolated vertices are allowed, including as placeholders for vertices
omitted from a branching, and an empty vertex type is allowed in this case. With `root = some r`,
require `H`'s digraph to be a `Digraph.IsRootedTree` at `r`: it is acyclic, there is no arc into
`r`, every other vertex has exactly one incoming arc, and `r` reaches every vertex (including
itself by a length-zero walk). That the last three conditions already imply acyclicity is proved
separately by `Digraph.isRootedTree_iff`, not by this definition. This is the spanning
out-arborescence case. For a vertex type with decidable equality, applying it to both transposes
gives the spanning in-arborescence case. See Edmonds, *Optimum Branchings*, Sections 1–2, p. 233
and Section 4, p. 235, and Chu and Liu, *On the Shortest Arborescence of a Directed Graph*,
Section I, pp. 1396–1397 (not read; unverified).

## Remarks

The parent-function description of a spanning in-arborescence is stated on [Parent maps for spanning in-arborescences](is-branching-transpose-some-iff-exists-p.md), its degree and reachability description on [Spanning in-arborescence criterion](is-branching-transpose-some-iff.md), and the cost of a parent function $p$ for arc costs $c$, the sum of $c(v, p(v))$ over $v \ne r$, on [Parent-map arc cost](parent-cost-eq-sum-arcs.md).

The source's claims beyond the statement above. A branching is, in exactly one way, a union of pairwise disjoint arborescences (Edmonds, *Optimum Branchings*, Section 1, p. 233).

## Sources

- J. Edmonds, "Optimum Branchings", Journal of Research of the National Bureau of Standards, Section B 71B(4), 1967.
- Y.-J. Chu and T.-H. Liu, "On the Shortest Arborescence of a Directed Graph", Scientia Sinica 14, 1965.
- A. Schrijver, "Combinatorial Optimization: Polyhedra and Efficiency", Springer, 2003.
