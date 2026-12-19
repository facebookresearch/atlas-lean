# Equatorial coordinates of the stereographic projection

Let $S^2$ be the unit sphere centered at the origin in $\mathbb R^3$, with north pole $N=(0,0,1)$. Identify $p+iq\in\mathbb C$ with $(p,q,0)$ for real $p,q$, and write $\widehat{\mathbb C}=\mathbb C\cup\{\infty\}$. Let $\varphi:S^2\to\widehat{\mathbb C}$ be stereographic projection from $N$ onto this equatorial plane.

For $P=(x,y,z)\in S^2$ with $z\ne 1$, the line $N+t(P-N)$, $t\in\mathbb R$, meets the plane at the unique parameter $t=1/(1-z)$. Its intersection point is

$$
\varphi(P)=\left(\frac{x}{1-z},\frac{y}{1-z},0\right).
$$

At the pole the value is $\varphi(N)=\infty$.

## Depends on

- [Stereographic projection onto the extended complex plane](stereographic-projection.md)
- [Unit Sphere](../../not-yet-classified/sphere-restriction-exponent/unit-sphere.md)
- [Extended complex plane](extended-complex-plane.md)

## Proof depends on

None.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://raw.githubusercontent.com/matthbeck/matthbeck.github.io/17828f268206b0e51ba4e29f2e711523eaaad471/papers/complex.pdf#page=55), edition 1.6 (August 2025), §3.3, Definition 3.3.1, p. 44, for the sphere, plane and pole convention; Proposition 3.3.3 and the first paragraph of its proof, p. 45, for the line parameter and the forward formula.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=19), v1.10, §1.3, p. 19, the definition before Figure 1.5, for the intersection and the value at the pole. Exercise 1.3.2 asks for the spherical-coordinate version, not the Cartesian formula.
