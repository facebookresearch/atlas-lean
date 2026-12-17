# Formula for the stereographic projection and its inverse

The stereographic projection $\varphi : S^2 \to \hat{\mathbb{C}}$ from the north pole $N = (0, 0, 1)$ is given by

$$\varphi(x, y, z) = \left(\frac{x}{1 - z}, \frac{y}{1 - z}, 0\right) \ \text{ if } z \neq 1, \qquad \varphi(0, 0, 1) = \infty.$$

It is a bijection from $S^2$ onto $\hat{\mathbb{C}}$, with inverse $\varphi^{-1}(\infty) = (0, 0, 1)$ and, for every point $(p, q, 0)$ of $\mathbb{C}$,

$$\varphi^{-1}(p, q, 0) = \left(\frac{2p}{p^2 + q^2 + 1}, \frac{2q}{p^2 + q^2 + 1}, \frac{p^2 + q^2 - 1}{p^2 + q^2 + 1}\right).$$

## Depends on

- [Stereographic projection onto the extended complex plane](stereographic-projection.md)
- [Unit Sphere](../../harmonic-analysis/fourier-transform/restriction-and-smoothing/sphere-restriction-exponent/unit-sphere.md)
- [Extended complex plane](extended-complex-plane.md)

## Expansion

Lebl, §1.3, p. 19, Fig. 1.5 and Exercises 1.3.1–1.3.2 give the projection convention and pose the polar-coordinate question; attach a readable source for both displayed Cartesian formulas in the unit-sphere, equatorial-plane normalization.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §3.3, Proposition 3.3.3, p. 45; §3.6, Exercise 3.6.24, p. 55.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=19), v1.10, §1.3, p. 19, Fig. 1.5 and the preceding definition, for the north-pole projection onto the equatorial plane and the value at the pole. A proof of bijectivity is posed as an exercise in Exercise 1.3.1; the spherical-coordinate expression is posed as an exercise in Exercise 1.3.2.
