# Multiplicity from the first nonzero Taylor coefficient

Suppose $a$ is an isolated zero of a holomorphic function $f:U\to\mathbb C$ on an open set $U\subseteq\mathbb C$. Write its expansion on a disc about $a$ as

$$
f(z)=\sum_{j=0}^{\infty} b_j(z-a)^j.
$$

The multiplicity of $a$ is the least index $j$ for which $b_j\ne 0$.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy on an open set means existence of a complex derivative at each of its points.
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md): open sets.
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md): open discs in the complex plane.
- [Factorization at a zero of a holomorphic function](factorization-at-a-holomorphic-zero.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Proof depends on

- [Every nonempty set of natural numbers has a least element](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-ordering-naturals.md)
- [Cauchy's root test, absolute convergence case](../../../../sequences-and-series/convergence/convergence-tests/root-test/summable-norm-of-root-test-tendsto-lt-on.md)

## Expansion

- Prove that a power series $f(z)=\sum_{n=0}^\infty c_n(z-p)^n$ converging on an open [disc](../../../../../Topology/metric-spaces/metric-open-ball.md) $\Delta_R(p)$ is [complex differentiable](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) throughout $\Delta_R(p)$, with derivative $f'(z)=\sum_{n=1}^\infty n c_n(z-p)^{n-1}$ likewise converging on $\Delta_R(p)$ (Lebl, 2026, §2.4, Proposition 2.4.2 and its proof, pp. 46–47, using the [root test](../../../../sequences-and-series/convergence/convergence-tests/root-test/summable-norm-of-root-test-tendsto-lt-on.md)).
- Prove that any function $f$ represented by such a convergent power series on $\Delta_R(p)$ admits complex derivatives of all orders on $\Delta_R(p)$, and its coefficients satisfy $c_n=f^{(n)}(p)/n!$ for every $n\ge 0$ (stated without proof in Lebl, 2026, §2.4, Corollary 2.4.3, p. 47).

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, ed. 1.6 (August 2025), §8.2, proof of Theorem 8.2.1, p. 126; §8.1, Theorem 8.1.1, p. 120, and Corollary 8.1.6, p. 122.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf), v1.10, Definition 5.1.2, p. 122, and proof of Lemma 5.1.1, p. 123 (multiplicity and the first nonzero coefficient in the expansion at the zero).
- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf), v1.10 (5 November 2026; PDF SHA-256 `e36ed0826abe88402553dcd96230899a6b6477988e29754878d10efbe818a1b1`), §2.4, Proposition 2.4.2 and Corollary 2.4.3, pp. 46–47.

## Related topics

- [The divided differences at the base point are the Taylor coefficients](../isolated-singularities/iterate-dslope-self.md)
