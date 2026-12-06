# Ordered and unordered unit-distance counts

Let $P$ be a finite subset of the Euclidean plane and let $u(P)$ be its number of unordered unit-distance pairs. Then

$$
\#\{(p,q)\in P\times P : \operatorname{dist}(p,q)=1\}=2u(P).
$$

This includes the empty set and singletons: both counts are zero.

## Expansion

Statement prerequisites:

- [Number of unit distances](unit-dist-num.md)

## Remarks

Give $P$ the simple graph with an edge between two points exactly when their distance is one. The diagonal is excluded because $\operatorname{dist}(p,p)=0$. The ordered pairs are the darts of this graph, and the edges are the unordered pairs counted by $u(P)$. The two darts over an edge $\{p,q\}$ are $(p,q)$ and $(q,p)$, since distance is symmetric and $p\ne q$.

Apply `SimpleGraph.two_mul_card_edgeFinset` to this graph on the finite vertex type $P$. Its adjacency filter is the filter on $P\times P$ in the statement. It is also the `offDiag` filter in `unitDistNum`, since no diagonal pair passes the distance test. The filtered count is twice the edge count, so the natural-number division by two in `unitDistNum` recovers that edge count exactly.

## Sources

- The mathlib Community, [*mathlib4*, `SimpleGraph.dart_card_eq_twice_card_edges` and `SimpleGraph.two_mul_card_edgeFinset`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/DegreeSum.lean#L75-L107), for the two orientations of each edge and the ordered adjacency count.
- [Atlas, `distanceMultiplicity` and `unitDistNum`](https://github.com/facebookresearch/atlas-lean/blob/b1a2de3f4cb996d9a148a95d04495ffa123508a4/MathlibExt/Geometry/Metric.lean#L30-L43), for the off-diagonal filter and division by two.
