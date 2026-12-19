# Inverse of the equatorial stereographic projection

Let $S^2$ be the unit sphere centered at the origin in $\mathbb R^3$, with north pole $N=(0,0,1)$. Identify $p+iq\in\mathbb C$ with $(p,q,0)$ for real $p,q$, and write $\widehat{\mathbb C}=\mathbb C\cup\{\infty\}$. The stereographic projection $\varphi:S^2\to\widehat{\mathbb C}$ from $N$ onto this plane is a bijection. Its inverse sends $\infty$ to $N$ and has the following value at every finite point:

$$
\varphi^{-1}(p,q,0)=\left(\frac{2p}{1+p^2+q^2},\frac{2q}{1+p^2+q^2},\frac{p^2+q^2-1}{1+p^2+q^2}\right).
$$

## Depends on

- [Stereographic projection onto the extended complex plane](stereographic-projection.md)
- [Unit Sphere](../../not-yet-classified/sphere-restriction-exponent/unit-sphere.md)
- [Extended complex plane](extended-complex-plane.md)
- [Bijective function](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)

## Proof depends on

- [Equatorial coordinates of the stereographic projection](equatorial-coordinates-of-the-stereographic-projection.md)
- [A function on a nonempty set has a left inverse if and only if it is injective](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/one-sided-inverses.md)
- [A function has a right inverse if and only if it is surjective](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/right-inverse-iff-onto.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://raw.githubusercontent.com/matthbeck/matthbeck.github.io/17828f268206b0e51ba4e29f2e711523eaaad471/papers/complex.pdf#page=55), edition 1.6 (August 2025), §3.3, Definition 3.3.1, p. 44, for the normalization; Proposition 3.3.3 and the second part of its proof, p. 45, for bijectivity and the inverse at finite points and at infinity. Section 3.6, Exercise 3.6.24, p. 55, asks for the two composition checks.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=19), v1.10, §1.3, p. 19, Figure 1.5 and the surrounding text, for the projection convention and bijectivity. Exercise 1.3.1 asks for a proof of bijectivity.
