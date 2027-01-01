# Critical points of the Joukowsky map

Let $J(z)=z+1/z$ for $z\in\mathbb C\setminus\{0\}$. At every point of this domain the complex derivative is

$$
J'(z)=1-\frac{1}{z^2}.
$$

It vanishes precisely at $1$ and $-1$. The map is conformal, meaning that it preserves oriented angles between regular curves, at every point of its domain except those two.

## Depends on

- [Joukowski map](../../../../../Physics/not-yet-classified/part-04/ideal-airfoil-models/joukowski.md): specialize the parameter to one and exclude zero from the domain.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): take the derivative over the complex numbers.
- [Oriented angle of two vectors](../../../../../Geometry/euclidean-geometry/angles/euclidean-affine-spaces/oriented-angles/oriented-angle-of-vectors.md): the angle at an intersection is measured between nonzero tangent vectors and includes its orientation.

## Proof depends on

- [Derivative of an integer power over a normed field](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-an-integer-power.md): exponents $1$ and $-1$ over $\mathbb C$.
- [Fréchet derivative of a sum](../../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/sum.md): add the two complex differentials.
- The square roots of unity in $\mathbb C$ (`sq_eq_one_iff`) for the zeros of the derivative.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the derivative multiplies both tangent vectors in the angle-preservation criterion.
- [Local angle preservation at a point of nonzero complex derivative](../../../cauchy-theory/cauchy-riemann-equations/holomorphic-maps-preserve-angles.md): the criterion at a noncritical point.
- [Orientation-preserving conformal matrices in the plane](../../../cauchy-theory/cauchy-riemann-equations/conformality-and-complex-differentiability/angle-preserving-matrices-and-positive-scaled-rotations.md): the rotation and positive scaling preserve the sense of the angle.

## Sources

- A. Eremenko, [*Why airplanes fly, and ships sail*](https://www.math.purdue.edu/~eremenko/dvi/airplanes.pdf#page=4), 1 December 2022, Example 1, p. 4, and Example 2, (7), p. 5. The map here is Eremenko's $F=2J$ in Example 1, not the half-scaled function denoted there by $J$. Example 1 gives the derivative. Equation (7) gives the critical points at circulation parameter $a=0$.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=31), version 1.10, 5 November 2026, §2.2, Propositions 2.2.4(i) and 2.2.5(i), p. 31 (sum and integer power rules), and [Proposition 2.2.9 and Corollary 2.2.10](https://www.jirka.org/ca/ca.pdf#page=38), pp. 38–39 (signed angles of nonzero tangents and the nonvanishing derivative criterion).
- Mathlib, [`sq_eq_one_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Commute.lean#L172-L173), for the two roots in a ring without zero divisors.
- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 19 December 2026 (ISBN 978-0-6485736-0-9), chapter 6, [“Joukowsky Airfoil,” subsection “The Joukowsky map”](https://complex-analysis.com/content/joukowsky_airfoil.html#section1), the derivative display immediately after the defining equation.
- The same text and version, chapter 6, [“Conformal Mapping,” subsection “Analytic functions,” Theorem 1](https://complex-analysis.com/content/conformal_mapping.html#section2), for the angle criterion at a noncritical point.
