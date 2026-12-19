# Contour integral for the inverse value of an injective holomorphic function

Let $U\subseteq\mathbb C$ be open and $f:U\to\mathbb C$ holomorphic and injective. Take $r>0$ with $\overline{\Delta_r(p)}\subseteq U$. For a target value $w\in f(\Delta_r(p))$, the unique preimage is

$$f^{-1}(w)=\frac{1}{2\pi i}\int_{\partial\Delta_r(p)}\frac{z f'(z)}{f(z)-w}\,dz,$$

where the circle is traced counterclockwise. Here $w$ is taken in the image of the open disc, not on its image boundary.

The boundary is traversed as $z(t)=p+r e^{it}$ for $0\le t\le2\pi$.

## Depends on

- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Circle in the plane](../../../../../Geometry/euclidean-geometry/circles-and-conics/descartes-and-apollonian-packings/apollonian-circle-packings/plane-circle.md)
- [Closed Disc](../../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem7040/closed-disc.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Open unit disc](../../riemann-mapping-theorem/unit-disk.md)
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md): the source and target of the local inverse lie in the ordinary complex plane.

## Proof depends on

- [Residue of $f/g$ at a simple zero of $g$](../../../cauchy-theory/isolated-singularities-laurent-series-and-residues/residues/residue-of-a-quotient-at-a-simple-zero.md): evaluates the numerator divided by the denominator derivative at the unique preimage.
- [An injective holomorphic map has nonvanishing derivative](../deriv-ne-zero-of-inj-on.md): at the unique preimage $a$, $f'(a)\ne 0$, so $f-w$ has a simple zero there.
- [Circle integrals of functions with simple poles](../../../cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/circle-integral-eq-sum-residue-of-simple.md): the local principal-part coefficient at $a$ is $a$; the contour integral recovers it, including when it vanishes.
- [Principal part of the inverse-value integrand](principal-part-of-inverse-value-integrand.md): separates the term $a/(z-a)$ from a holomorphic remainder and shows why there is no pole when $a=0$.

## Expansion


The principal-part formula identifies the term $a/(z-a)$ at the unique preimage $a$ and covers the removable case $a=0$. The remaining contour step is to check that $f-w$ has no boundary zero and apply the residue theorem with winding number one about $a$ (Lebl, §5.3, Theorem 5.3.2, p. 132; §5.6, proof of Lemma 5.6.2, p. 147).

## Related topics

- [The derivative of the inverse of an injective holomorphic map](../has-deriv-at-inv-fun-on.md): this gives the derivative of the inverse on its range, not the inverse value as a contour integral.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §5.6, Lemma 5.6.2, pp. 146–147 and the proof on p. 147; §5.3, Proposition 5.3.5, p. 133, for a quotient with a simple denominator zero. The proof of Proposition 5.3.5 is posed as Exercise 5.3.2, p. 133.
