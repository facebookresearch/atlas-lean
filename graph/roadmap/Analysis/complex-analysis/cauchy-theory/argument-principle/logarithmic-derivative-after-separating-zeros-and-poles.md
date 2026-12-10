# Logarithmic derivative after separating zeros and poles

Let $U\subseteq\mathbb C$ be a region and let $f$ be holomorphic there except at its poles. Suppose that its zeros in $U$ form a finite set $Z$ and its poles in $U$ form a finite set $P$. Write $m_a$ for the multiplicity of a zero $a\in Z$ and $n_b$ for the order of a pole $b\in P$. There is a holomorphic function $h:U\to\mathbb C$ with no zeros in $U$ such that, for every $z\in U\setminus (Z\cup P)$,

$$
\frac{f'(z)}{f(z)}=
\sum_{a\in Z}\frac{m_a}{z-a}
-\sum_{b\in P}\frac{n_b}{z-b}
+\frac{h'(z)}{h(z)}.
$$

## Depends on

- [Logarithmic derivative of a complex function](complex-logarithmic-derivative.md)
- [Multiplicity of a root of $f = w$](../../entire-functions/tur-n-s-three-value-problem/root-mult.md): here the target value is $0$.
- [Multiplicity of a pole](../../entire-functions/tur-n-s-three-value-problem/pole-mult.md)
- [Classification of isolated singularities](../isolated-singularity-trichotomy.md): the pole case.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy is complex differentiability throughout an open set.
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)

## Proof depends on

- [Logarithmic derivative of a product](logarithmic-derivative-of-a-product.md)

## Expansion

Attach factorization by the linear powers at zeros and poles (§8.2, Theorem 8.2.1, pp. 125–126; §9.1, Corollary 9.1.7, p. 141) and the differentiation rule for their integer powers (§2.2, Proposition 2.2.5(d), p. 27).

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/papers/complex.pdf#page=157), ed. 1.6 (August 2025), §9.3, equations (9.1)–(9.2), p. 147, and the combined identity in the first display of the proof of Theorem 9.3.2, p. 148. For the factors and their exponents see §8.2, Theorem 8.2.1, pp. 125–126, and §9.1, Corollary 9.1.7 and Definition 9.1.8, p. 141.
