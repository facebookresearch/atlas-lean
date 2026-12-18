# Reinsertion of a short-arc Q-minimizing pair

Let $M$ be a finite set of size $n$, let $d:M\times M\to\mathbb R_{\ge 0}$ be symmetric with zero diagonal, and let $\Theta=(x_1,\ldots,x_n)$ be an ordering compatible with $d$. For distinct $a,b\in M$, set

$$Q_d(a,b)=(n-2)d(a,b)-\sum_{z\in M}d(a,z)-\sum_{z\in M}d(b,z).$$

Suppose $3\le r\le\lceil n/2\rceil$ is an integer and $(x_1,x_r)$ minimizes $Q_d$ over all pairs of distinct elements of $M$. Removing $x_r$ and inserting it immediately after $x_1$, without changing the relative order of the other elements, yields another ordering compatible with $d$.

## Depends on

- [Compatibility of a distance with an ordering](distance-compatible-with-ordering.md)
- [Neighbor-joining Q-criterion](../../../distance-methods/neighbor-joining/q-criterion.md)

## Proof depends on

- [The Q-criterion inequality for an ordering-compatible split](split-q-criterion-inequality.md)

## Sources

- D. Bryant, V. Moulton and A. Spillner, Consistency of the Neighbor-Net algorithm, Algorithms for Molecular Biology 2 (2007), article 8, doi:10.1186/1748-7188-2-8, proof of Theorem 4.8, reinsertion argument.
