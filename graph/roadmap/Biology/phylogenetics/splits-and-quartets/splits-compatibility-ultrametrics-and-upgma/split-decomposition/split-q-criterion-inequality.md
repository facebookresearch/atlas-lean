# The Q-criterion inequality for an ordering-compatible split

Let $M$ be a finite set of size $n$ with ordering $\Theta=(x_1,\ldots,x_n)$, let $3\le r\le\lceil n/2\rceil$ be an integer, and let $S=\{A,B\}$ be a split compatible with $\Theta$. For $a,b\in M$, define

$$Q_S(a,b)=(n-2)d_S(a,b)-\sum_{z\in M}d_S(a,z)-\sum_{z\in M}d_S(b,z),$$

where $d_S$ is the split metric of $S$. Then

$$\sum_{\ell=1}^{r-1}Q_S(x_\ell,x_{\ell+1})-(r-1)Q_S(x_1,x_r)\le 0.$$

The inequality is strict if both blocks have at least two elements and $x_1$ and $x_r$ belong to different blocks.

## Depends on

- [Compatibility of a split with an ordering](split-compatible-with-ordering.md)
- [Split Metric](split-metric.md)
- [Neighbor-joining Q-criterion](../../../distance-methods/neighbor-joining/q-criterion.md)

## Proof depends on

None.

## Sources

- D. Bryant, V. Moulton and A. Spillner, Consistency of the Neighbor-Net algorithm, Algorithms for Molecular Biology 2 (2007), article 8, doi:10.1186/1748-7188-2-8, Lemma 4.7.
