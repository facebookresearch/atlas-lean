# Entire functions with prescribed zero multiplicities

Let $(c_k)$ be a finite or infinite sequence of distinct points of $\mathbb C$ with no finite accumulation point, and let $m_k$ be positive integers. There exists an entire function whose zeros are exactly the $c_k$ and whose order at $c_k$ is $m_k$.

## Depends on

- [Entire functions](../growth-of-entire-functions-along-continua/entire.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): accumulation points are taken in the usual complex metric.
- [Multiplicity of a root of $f = w$](../value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md): the value whose roots are prescribed is zero.

## Proof depends on


- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): closed discs in the complex plane are compact.
- [Every infinite subset of a compact space has a limit point](../../../../Topology/compactness/compact-implies-limit-point-compact.md): each fixed disc therefore meets only finitely many of the distinct prescribed points. Repeating each according to its finite multiplicity leaves only finitely many entries in each disc, as needed for the geometric-tail estimate.
- [Tail of a geometric series](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): the majorant in the construction has a summable geometric tail on each fixed disc.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): applied to the deviations of the factors from one on each fixed disc.
- [Locally uniform limits of holomorphic functions are holomorphic](../../cauchy-theory/locally-uniform-limit-of-holomorphic.md): the partial products have an entire limit.
- [Elementary factors for products with prescribed zeros](../../weierstrass-products-on-open-sets/elementary-factor.md)
- [The simple zero of a scaled elementary factor](elementary-factor-simple-zero.md)
- [Deviation of an elementary factor from one](elementary-factor-deviation-bound.md)

## Expansion

Establish the compact-uniform product criterion for holomorphic factors: if the series of absolute deviations from one converges uniformly on every compact subset of an open set, the partial products converge uniformly on those subsets to a holomorphic limit. The passage from sums to products uses Propositions 8.1.7–8.1.8. The pointwise zero test uses Proposition 8.1.4: the limit vanishes at a point exactly when some factor does (§8.1, pp. 197–199, culminating in Corollary 8.1.9).

For the construction in Theorem 8.2.4, list the nonzero prescribed points as $(a_n)$, repeating each $c_k\ne 0$ exactly $m_k$ times. In the infinite case, each closed disc contains only finitely many entries. Thus on $|z|\le r$ with $r>0$, all sufficiently late factors $E_{n-1}(z/a_n)$ deviate from one by at most $2^{-n}$. Apply the compact-uniform product criterion to this sequence. At each nonzero prescribed point, separate its finitely many vanishing factors and apply the criterion to the remaining factors, whose product is holomorphic and nonzero there. Each separated factor has a simple zero, so their number gives the exact prescribed order. Every factor equals one at the origin, so multiply the product by $z^m$, where $m$ is the prescribed order at zero or $m=0$ if zero is not prescribed. In the finite case use a finite product, with the empty product equal to one (§8.2.1, pp. 200–201).

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=201), version 1.10 (November 5, 2026), §8.2, Theorem 8.2.4, p. 201; finite sequences and elementary factors on p. 200; §8.1, Corollary 8.1.9, p. 199.

## Related topics

- [Weierstrass theorem on prescribed simple zeros](../weierstrass-factorization.md): the case $m_k=1$ for every $k$.
