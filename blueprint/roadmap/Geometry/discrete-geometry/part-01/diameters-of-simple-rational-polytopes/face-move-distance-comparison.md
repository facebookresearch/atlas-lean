# Comparing face-move and ordinary graph distances

Let $P$ be a polytope whose ordinary vertex graph is connected, and let $m\geq 1$ be an integer. The $m$-move graph has the same vertices as the ordinary graph and joins two distinct vertices when they lie on a common face of dimension at most $m$. Write $d_1(u,v)$ and $d_m(u,v)$ for the lengths of shortest walks in these graphs. The $m$-move graph is connected, and

$$
d_m(u,v)\leq d_1(u,v)
$$

for any vertices $u,v$.

## Remarks

Each ordinary edge is itself a face of dimension one, so every ordinary walk is also an $m$-move walk of the same length. This gives connectedness and the distance inequality.

## Expansion

A converse estimate is available under an extra hypothesis. Suppose that for one fixed natural number $L$, every $m$-move can be replaced by an ordinary walk of length at most $L$. Take a shortest $m$-move walk from $u$ to $v$ and concatenate an ordinary replacement for each of its steps. This gives an ordinary walk of length at most $L\,d_m(u,v)$, so

$$
d_1(u,v)\leq L\,d_m(u,v).
$$

Taking maxima over vertex pairs gives the corresponding diameter inequalities. The replacement argument does not supply a bound on $L$.

Statement prerequisites:

- [The graph of a polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/graph.md)
- [Faces of a convex polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces.md)
- [Dimension of a polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/dim.md)

## Sources

- The mathlib Community, [*mathlib4*, `SimpleGraph.edist_anti`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Metric.lean#L196-L200) and [`SimpleGraph.edist_ne_top_iff_reachable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Metric.lean#L121-L125), for reachability under adding edges, and [`SimpleGraph.Reachable.dist_anti`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Metric.lean#L371-L382), for distance monotonicity under adding edges.
- For the derived estimate: [*mathlib4*, `SimpleGraph.Connected.exists_walk_length_eq_dist` and `SimpleGraph.dist_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Metric.lean#L222-L231), for shortest walks and bounding distance by a walk's length, and [walk concatenation in the triangle inequality](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Metric.lean#L277-L282).
