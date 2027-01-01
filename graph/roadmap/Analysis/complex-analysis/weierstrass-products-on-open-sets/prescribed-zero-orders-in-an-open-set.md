# Prescribing zero orders on an arbitrary open subset of the plane

Let $U$ be open in $\mathbb C$. Specify distinct points $c_k\in U$ with no limit point in $U$, and a positive integer $m_k$ at each point. There is a holomorphic function on $U$ whose zero set is exactly the specified points, with a zero of order $m_k$ at $c_k$. No condition excludes accumulation at points of $\partial U$ outside $U$.

## Depends on

- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Multiplicity of a root of $f = w$](../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Topological space](../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

- [Disc estimate for the deviations of elementary factors from one](unit-disc-factor-estimate.md): the factors for points approaching the boundary are evaluated at $(a_n-p_n)/(z-p_n)$, with $p_n$ a nearest point outside $U$. On compact subsets these arguments eventually have modulus at most one half.
- [Compact-uniform absolute convergence of a product of holomorphic functions](holomorphic-product-and-zeros.md): apply the convergence and zero criterion to the near-boundary product.
- [Every infinite subset of a compact space has a limit point](../../../Topology/compactness/compact-implies-limit-point-compact.md): a bounded subsequence uniformly separated from the complement would have a limit point in $U$.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): the geometric majorant controls the tail of the factor deviations on each compact subset.
- [Splitting a zero list by distance to the complement](splitting-a-zero-list-by-distance-to-the-complement.md): the distances to the complement tend to zero in the first list, and the second list, if infinite, escapes to infinity.
- [A holomorphic product for zeros near the boundary](holomorphic-product-for-zeros-near-the-boundary.md): the product realizes precisely the prescribed orders in the first list.

## Expansion


The distance-to-complement split and the near-boundary product are accounted for. Attach the entire product with prescribed multiplicities (Theorem 8.2.4, p. 201) for the list escaping to infinity and for the case $U=\mathbb C$.

## Related topics

- [Weierstrass theorem on prescribed simple zeros](../entire-functions/weierstrass-factorization.md): the existing whole-plane statement prescribes simple zeros only.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §8.2.3, Theorem 8.2.7 and its proof, pp. 205–206, including Figure 8.1.
