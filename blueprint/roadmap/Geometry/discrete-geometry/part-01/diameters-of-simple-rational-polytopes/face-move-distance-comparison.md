# Comparing face-move and ordinary graph distances

Let $P$ be a polytope whose ordinary vertex graph is connected, and let $m\geq 1$ be an integer. The $m$-move graph has the same vertices as the ordinary graph and joins two distinct vertices when they lie on a common face of dimension at most $m$. Write $d_1(u,v)$ and $d_m(u,v)$ for the lengths of shortest walks in these graphs. The $m$-move graph is connected, and

$$
d_m(u,v)\leq d_1(u,v)
$$

for any vertices $u,v$. If, moreover, every $m$-move can be replaced by an ordinary walk of length at most $L$, for one fixed natural number $L$, then

$$
d_1(u,v)\leq L\,d_m(u,v).
$$

## Depends on

- [The graph of a polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/graph.md)
- [Faces of a convex polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces.md)
- [Dimension of a polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/dim.md)

## Remarks

Each ordinary edge is itself a face of dimension one, so every ordinary walk is also an $m$-move walk of the same length. This gives connectedness and the first bound. For the second bound, take a shortest $m$-move walk and concatenate an ordinary replacement for each of its steps. The resulting walk has at most $L$ times as many edges. The same comparisons hold for the graph diameters by taking maxima over vertex pairs. The comparison does not give a bound on the replacement length $L$.

## Sources

- The mathlib Community, [*mathlib4*, `SimpleGraph.Connected.exists_walk_length_eq_dist` and `SimpleGraph.dist_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Metric.lean#L222-L231), for shortest walks and bounding distance by a walk's length.
- The mathlib Community, [*mathlib4*, `SimpleGraph.Reachable.dist_anti`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Metric.lean#L371-L382), for monotonicity under adding edges, and [walk concatenation in the triangle inequality](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Metric.lean#L277-L282).
