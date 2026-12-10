# Factorization at a zero of a holomorphic function

Let $f:U\to\mathbb C$ be holomorphic on the open set $U\subseteq\mathbb C$, and let $a\in U$ satisfy $f(a)=0$. Exactly one of the following occurs:

- On some open disc about $a$ contained in $U$, the function $f$ vanishes everywhere.
- There is a positive integer $m$ and a holomorphic function $h:U\to\mathbb C$ with $h(a)\ne 0$ such that $f(z)=(z-a)^m h(z)$ throughout $U$. This exponent is unique: it is the multiplicity of the zero. The zero is isolated, in the sense that $a$ is the only zero in some open disc about $a$.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy on an open set means existence of a complex derivative at each of its points.
- [Topological space](../../../../Topology/topological-spaces/topological-space.md): open sets.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): open discs in the complex plane.

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md): the local expansion on a disc about the zero.
- [Every nonempty set of natural numbers has a least element](../../../../Order/ordered-sets/well-ordering-naturals.md)

## Expansion

Attach holomorphy of the shifted power series and uniqueness of its coefficients (§8.1, Theorem 8.1.1, p. 120, and Corollary 8.1.6, p. 122), together with the differentiation and continuity rules used for the factor (§2.2, Proposition 2.2.5(c)–(e), p. 27).

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/papers/complex.pdf), ed. 1.6 (August 2025), §8.2, Theorem 8.2.1, pp. 125–126.

## Related topics

- [Local normal form at a zero, meromorphic order](exists-eq-pow-of-meromorphic-order-at-eq.md)
- [A holomorphic function not identically zero has finitely many zeros in a disc](../finite-zeros-in-ball-of-not-identically.md)
- [Multiplicity of a root of $f = w$](../../entire-functions/tur-n-s-three-value-problem/root-mult.md): multiplicity defined through the meromorphic order.
