# Complex reciprocation as a half-turn of the Riemann sphere

Identify $\mathbb C$ with the equatorial plane in $\mathbb R^3$ by $(p,q,0)\leftrightarrow p+iq$. On the unit sphere $S^2$, take the north pole $N=(0,0,1)$. For $P\ne N$, let $\Phi(P)$ be the intersection of the line through $N$ and $P$ with the equatorial plane, and set $\Phi(N)=\infty$. In coordinates, $\Phi(X,Y,Z)=(X+iY)/(1-Z)$ when $Z\ne1$.

Let $J$ be the reciprocal map on $\mathbb C\cup\{\infty\}$: it sends a nonzero finite $z$ to $1/z$ and interchanges $0$ and $\infty$. On the sphere it acts as the half-turn about the $X$-axis:

$$
(\Phi^{-1}\circ J\circ\Phi)(X,Y,Z)=(X,-Y,-Z).
$$

## Depends on

- [Unit Sphere](../../../../not-yet-classified/sphere-restriction-exponent/unit-sphere.md): the sphere has radius one and center the origin.
- [Tri Hex Plane Coordinates](../../../../../StatisticalMechanics/random-cluster-model/infinite-volume-random-cluster-measures/tri-hex/plane-positions-of-the-triangular-and-hexagonal/tri-hex-plane-coordinates.md): the identification of the equatorial plane with the complex plane.
- [Inv](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/the-riemann-sphere/inv.md): reciprocation includes the north and south pole cases.

## Proof depends on

- [Inv coe](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/the-riemann-sphere/inv-coe.md): reciprocation sends the finite value $0$ to $\infty$.
- [Inv infty](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/the-riemann-sphere/inv-infty.md): reciprocation sends $\infty$ to $0$.

## Expansion

Attach the rectangular-coordinate formula for a reciprocal and the equator-normalized identity $p^2+q^2=(1+Z)/(1-Z)$ for $p+iq=\Phi(X,Y,Z)$. Lebl §1.3 gives the projection convention and the values at the poles. Supply a source for the displayed squared-modulus identity in this normalization and for the identification of reciprocation with the half-turn about the $X$-axis.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §3.3, Definition 3.3.1, p. 44, Proposition 3.3.3, p. 45, and pp. 46–47; §3.2, p. 42.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf), version 1.10, §1.3, pp. 18–19, for reciprocation at zero and infinity and stereographic projection from the north pole of the unit sphere onto the equatorial plane.
- Pinned Mathlib references: [Real part of a complex reciprocal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L686 "Complex.inv_re"), [Imaginary part of a complex reciprocal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L689 "Complex.inv_im"), [Squared modulus in real coordinates](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L516 "Complex.normSq_apply").
