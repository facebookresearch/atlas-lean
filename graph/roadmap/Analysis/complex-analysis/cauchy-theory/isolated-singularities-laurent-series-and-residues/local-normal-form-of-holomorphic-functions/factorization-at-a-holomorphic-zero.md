# Factorization at a zero of a holomorphic function

Let $f:U\to\mathbb C$ be holomorphic on the open set $U\subseteq\mathbb C$, and let $a\in U$ satisfy $f(a)=0$. Exactly one of the following occurs:

- On some open disc about $a$ contained in $U$, the function $f$ vanishes everywhere.
- There is a positive integer $m$ and a holomorphic function $h:U\to\mathbb C$ with $h(a)\ne 0$ such that $f(z)=(z-a)^m h(z)$ throughout $U$. This exponent is unique: it is the multiplicity of the zero. The zero is isolated, in the sense that $a$ is the only zero in some open disc about $a$.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy on an open set means existence of a complex derivative at each of its points.
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md): open sets.
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md): open discs in the complex plane.

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md): the local expansion on a disc about the zero.
- [Every nonempty set of natural numbers has a least element](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-ordering-naturals.md)
- [Cauchy's root test, absolute convergence case](../../../../sequences-and-series/convergence/convergence-tests/root-test/summable-norm-of-root-test-tendsto-lt-on.md)

## Expansion

Attach holomorphy of the shifted power series and uniqueness of its coefficients (Lebl, Proposition 2.4.2 and Corollary 2.4.3, pp. 46–47), together with the differentiation and continuity rules used for the factor (Lebl, Propositions 2.2.4–2.2.5, p. 31, and 2.1.3, p. 27).

- Prove that a power series $f(z)=\sum_{n=0}^\infty c_n(z-p)^n$ converging on an open [disc](../../../../../Topology/metric-spaces/metric-open-ball.md) $\Delta_R(p)$ is [complex differentiable](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) throughout $\Delta_R(p)$, with derivative $f'(z)=\sum_{n=1}^\infty n c_n(z-p)^{n-1}$ likewise converging on $\Delta_R(p)$ (Lebl, 2026, §2.4, Proposition 2.4.2 and its proof, pp. 46–47, using the [root test](../../../../sequences-and-series/convergence/convergence-tests/root-test/summable-norm-of-root-test-tendsto-lt-on.md)).
- Prove that any function $f$ represented by such a convergent power series on $\Delta_R(p)$ admits complex derivatives of all orders on $\Delta_R(p)$, and its coefficients satisfy $c_n=f^{(n)}(p)/n!$ for every $n\ge 0$ (stated without proof in Lebl, 2026, §2.4, Corollary 2.4.3, p. 47).

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, ed. 1.6 (August 2025), §8.2, Theorem 8.2.1, pp. 125–126; §8.1, Theorem 8.1.1, p. 120, and Corollary 8.1.6, p. 122; §2.2, Proposition 2.2.5(c)–(e), p. 27.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf), v1.10, proof of Theorem 2.4.7, p. 50, and Corollary 3.3.2, p. 73 (local vanishing or isolation); Lemma 5.1.1, Definition 5.1.2 and the proof of the lemma, pp. 122–123 (factor on the whole open set, unique positive exponent and multiplicity).
- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf), v1.10 (5 November 2026; PDF SHA-256 `e36ed0826abe88402553dcd96230899a6b6477988e29754878d10efbe818a1b1`), §2.4, Proposition 2.4.2 and Corollary 2.4.3, pp. 46–47.

## Related topics

- [Local normal form at a zero, meromorphic order](exists-eq-pow-of-meromorphic-order-at-eq.md)
- [If a function is holomorphic on a neighbourhood of a closed disc of positive radius and is not identically zero on its interior, it has finitely many zeros in that interior](../finite-zeros-in-ball-of-not-identically.md)
- [Multiplicity at a prescribed value](../../../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md): multiplicity defined through the meromorphic order.
