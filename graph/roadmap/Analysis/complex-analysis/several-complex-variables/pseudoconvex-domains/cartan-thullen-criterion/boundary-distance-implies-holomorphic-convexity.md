# Boundary-distance preservation implies holomorphic convexity

Let $U\subsetneq\mathbb C^n$ be a domain. Suppose that $\operatorname{dist}(K,\partial U)=\operatorname{dist}(\widehat K_U,\partial U)$ for every nonempty $K$ relatively compact in $U$. Then $U$ is holomorphically convex: the relative holomorphic hull of every such $K$ is again relatively compact in $U$.

## Depends on

- [Holomorphic hull relative to a domain](relative-holomorphic-hull.md)
- [Preservation of distance to the boundary by holomorphic hulls](boundary-distance-condition.md)
- [Pseudoconvex domains](../is-pseudoconvex-domain.md): the compact-hull formulation of holomorphic convexity.
- [Compact space](../../../../../Topology/topological-spaces/compact-space.md)

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md): Euclidean bounded closed sets are compact. The coordinate functions bound the hull and the boundary-distance hypothesis keeps its closure inside $U$.
- [The distance to a set is 1-Lipschitz](../../../../../Topology/metric-spaces/distance-to-a-set.md) and [The distance to a nonempty set vanishes exactly on its closure](../../../../../Topology/metric-spaces/distance-to-a-set-vanishes-exactly-on-the-closure.md): distance to the closed boundary is continuous and positive inside the proper domain.
- [A continuous function attains its minimum on a nonempty compact set](../../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): on the compact closure of $K$ in $U$, the boundary distance therefore has a positive minimum.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §2.6, Theorem 2.6.3(ii) ⇒ (iii), pp. 100–101, and Definition 2.6.1, p. 98. Lebl states the implication as immediate; the coordinate bounds and compactness argument indicated here spell it out.
