# Lipton–Tarjan planar separator theorem

Every planar graph admits a small balanced vertex separator of size $O(\sqrt{n})$ computable in linear time, enabling divide-and-conquer algorithms and subexponential exact algorithms on planar graphs.

**Theorem (Lipton and Tarjan, 1979).** Let $G = (V, E)$ be an $n$-vertex planar graph with nonnegative vertex weights summing to at most $1$. Then there exists a partition of $V$ into three disjoint sets $A, B, C$ such that:

1. No edge of $G$ has one endpoint in $A$ and the other in $B$.
2. Both $A$ and $B$ have total vertex weight at most $2/3$ (in the unweighted case, $|A|, |B| \le 2n/3$).
3. $|C| \le \sqrt{8n} \le 2.83\sqrt{n}$ (the second inequality is strict for $n > 0$).

Moreover, given a combinatorial planar embedding of $G$, such a partition $(A, B, C)$ can be computed deterministically in $O(n)$ time.

## Depends on

- [Straight-line planar graph](../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/is-planar.md)

## Proof depends on

- [Edge and face bounds for planar graphs](../../../GraphTheory/planar-graphs-and-minors/edge-and-face-bounds-for-planar-graphs.md)

## Expansion

Formalize combinatorial planar embeddings (rotation systems and faces), triangulations of planar graphs, and weighted vertex separators. Prove the two main steps: (1) the fundamental-cycle separator lemma for any triangulated planar graph with a spanning tree of radius $r$ (some non-tree edge forms a fundamental cycle separating the interior and exterior each to weight at most $2/3$, giving a separator of size at most $2r + 1$); and (2) BFS layering on $G$ to choose two small levels $L_1, L_2$ bracketing the middle weight layer such that $|L_1| + |L_2| + 2(L_2 - L_1) \le \sqrt{8n}$, contracting the layers above $L_1$ into a root to obtain a spanning tree of radius $L_2 - L_1$ and applying step (1).

## Sources

- R. J. Lipton and R. E. Tarjan, "A separator theorem for planar graphs", *SIAM Journal on Applied Mathematics* 36(2) (1979), 177–189.
