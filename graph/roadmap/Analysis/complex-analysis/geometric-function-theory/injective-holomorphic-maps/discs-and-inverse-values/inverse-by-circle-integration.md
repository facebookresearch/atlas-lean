# Contour integral for the inverse value of an injective holomorphic function

Let $U\subseteq\mathbb C$ be open and $f:U\to\mathbb C$ holomorphic and injective. Take $r>0$ with $\overline{\Delta_r(p)}\subseteq U$. For a target value $w\in f(\Delta_r(p))$, the unique preimage is

$$f^{-1}(w)=\frac{1}{2\pi i}\int_{\partial\Delta_r(p)}\frac{z f'(z)}{f(z)-w}\,dz,$$

where the circle is traced counterclockwise. Here $w$ is taken in the image of the open disc, not on its image boundary.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Open unit disc](../../riemann-mapping-theorem/unit-disk.md)
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md): the source and target of the local inverse lie in the ordinary complex plane.

## Proof depends on

- [An injective holomorphic map has nonvanishing derivative](../deriv-ne-zero-of-inj-on.md): at the unique preimage $a$, $f'(a)\ne 0$, so $f-w$ has a simple zero there.
- [Circle integrals of functions with simple poles](../../../cauchy-theory/residue-theorem/circle-integral-eq-sum-residue-of-simple.md): the local principal-part coefficient at $a$ is $a$; the contour integral recovers it, including when it vanishes.

## Expansion

Attach Proposition 5.3.5 (p. 133; proof assigned in Exercise 5.3.2) for the quotient residue used in the proof of Lemma 5.6.2 (p. 147).

## Related topics

- [The derivative of the inverse of an injective holomorphic map](../has-deriv-at-inv-fun-on.md): this gives the derivative of the inverse on its range, not the inverse value as a contour integral.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §5.6, Lemma 5.6.2, pp. 146–147 and the proof on p. 147; §5.3, Proposition 5.3.5, p. 133, for a quotient with a simple denominator zero. The proof of Proposition 5.3.5 is posed as Exercise 5.3.2, p. 133.
