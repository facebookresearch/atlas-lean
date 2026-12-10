# Attainment of the fractional edge cover number

For a finite named join hypergraph, there is a [fractional edge cover](is-fractional-edge-cover.md) of total weight $\rho^*$, the [fractional edge cover number](fractional-edge-cover-number.md), and every fractional edge cover has total weight at least $\rho^*$. This includes empty headings and the empty family of relations.

## Proof sketch

Derived here, not stated by the cited sources: to see why the minimum exists, take weight one on each relation. Every vertex belongs to some heading, so this is feasible. Now clip any feasible weight vector at one coordinatewise: if a vertex meets a weight at least one, that relation alone still covers it; otherwise all its incident weights are unchanged. Clipping never increases cost. Thus it suffices to minimise on the feasible part of the unit cube. This set is nonempty and closed in a compact cube, and the sum of the weights is continuous.

## Sources

- Derived from the definition of the fractional edge cover number in A. Atserias, M. Grohe and D. Marx, *Size Bounds and Query Plans for Relational Joins*, SIAM J. Comput. 42(4) (2013), 1737–1767, §3.1, p. 1742.
