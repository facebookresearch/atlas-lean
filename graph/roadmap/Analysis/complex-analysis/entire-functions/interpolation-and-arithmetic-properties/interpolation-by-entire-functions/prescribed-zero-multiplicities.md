# Entire functions with prescribed zero multiplicities

Let $(c_k)$ be a finite or infinite sequence of distinct points of $\mathbb C$ with no finite accumulation point, and let $m_k$ be positive integers. There exists an entire function whose zeros are exactly the $c_k$ and whose order at $c_k$ is $m_k$.

## Depends on

- [Entire functions](../../growth-of-entire-functions/growth-of-entire-functions-along-continua/entire.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md): accumulation points are taken in the usual complex metric.
- [Multiplicity of a root of $f = w$](../../value-distribution-theory/tur-n-s-three-value-problem/root-mult.md): the value whose roots are prescribed is zero.

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md): closed discs in the complex plane are compact.
- [Every infinite subset of a compact space has a limit point](../../../../../Topology/compactness/compact-implies-limit-point-compact.md): each fixed disc therefore meets only finitely many of the distinct prescribed points. Repeating each according to its finite multiplicity leaves only finitely many entries in each disc, as needed for the geometric-tail estimate.
- [Tail of a geometric series](../../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): the majorant in the construction has a summable geometric tail on each fixed disc.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): applied to the deviations of the factors from one on each fixed disc.
- [Locally uniform limits of holomorphic functions are holomorphic](../../../cauchy-theory/locally-uniform-limit-of-holomorphic.md): the partial products have an entire limit.

## Expansion

Attach the elementary factors and their simple-zero and deviation estimates (Definition 8.2.1 and Lemma 8.2.3, p. 200), and the compact-uniform product criterion and zero test (§8.1, pp. 198–199, culminating in Corollary 8.1.9), applied to the nonzero prescribed points, each repeated according to its order. Multiply the product by $z^m$, where $m$ is the order prescribed at zero, or $m=0$ if zero is not prescribed (Theorem 8.2.4, p. 201).

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=201), version 1.10 (November 5, 2026), §8.2, Theorem 8.2.4, p. 201; finite sequences and elementary factors on p. 200; §8.1, Corollary 8.1.9, p. 199.

## Related topics

- [Weierstrass theorem on prescribed simple zeros](../../zeros-of-entire-functions/weierstrass-factorization.md): the case $m_k=1$ for every $k$.
