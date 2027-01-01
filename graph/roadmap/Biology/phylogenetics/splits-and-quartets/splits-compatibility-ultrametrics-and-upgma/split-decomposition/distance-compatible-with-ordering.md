# Compatibility of a distance with an ordering

Let $X$ be finite, let $\Theta$ be an ordering of $X$, and let $d:X\times X\to\mathbb R_{\ge 0}$ be symmetric with zero diagonal. Write $\mathcal S(X)$ for the set of all splits of $X$. The distance $d$ is compatible with $\Theta$ if there is a function $\omega:\mathcal S(X)\to\mathbb R_{\ge 0}$ such that every split with $\omega(S)>0$ is compatible with $\Theta$ and, for all $a,b\in X$,

$$d(a,b)=\sum_{S\in\mathcal S(X)}\omega(S)d_S(a,b),$$

where $d_S$ is the split metric of $S$.

## Depends on

- [Compatibility of a split with an ordering](split-compatible-with-ordering.md)
- [Split Metric](split-metric.md)

## Proof depends on

None.

## Sources

- D. Bryant, V. Moulton and A. Spillner, Consistency of the Neighbor-Net algorithm, Algorithms for Molecular Biology 2 (2007), article 8, doi:10.1186/1748-7188-2-8, Section 2.
