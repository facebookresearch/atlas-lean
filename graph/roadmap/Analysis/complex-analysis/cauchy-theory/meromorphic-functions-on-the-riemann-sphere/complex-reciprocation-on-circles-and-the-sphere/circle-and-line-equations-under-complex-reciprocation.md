# Circle and line equations under complex reciprocation

Let $A,B,C,D$ be real, with $B^2+C^2>4AD$. Suppose a nonzero complex number $z=x+iy$ belongs to the circle or line given by

$$
A(x^2+y^2)+Bx+Cy+D=0.
$$

Writing $1/z=u+iv$, its coordinates satisfy

$$
D(u^2+v^2)+Bu-Cv+A=0.
$$

## Depends on

- [Sphere Equation](../../../../../Geometry/euclidean-geometry/inversion/inversion-in-spheres-and-moebius-transformations/sphere-equation.md): the real quadratic equation defining the finite locus.
- [Tri Hex Plane Coordinates](../../../../../StatisticalMechanics/random-cluster-model/infinite-volume-random-cluster-measures/tri-hex/plane-positions-of-the-triangular-and-hexagonal/tri-hex-plane-coordinates.md): the two coordinates of each finite point.
- [Circle in the plane](../../../../../Geometry/euclidean-geometry/circles-and-conics/apollonian-circle-packings/plane-circle.md): a nondegenerate circle in the complex plane.
- [Hyperplane](../../../../../Geometry/euclidean-geometry/inversion/inversion-in-spheres-and-moebius-transformations/hyperplane.md): a straight line is a real affine hyperplane in the plane.

## Expansion

Attach the coordinate formulas for the real and imaginary parts of a complex reciprocal and its squared-modulus denominator. Lebl's hint to Exercise 1.1.1 gives these coordinates as part of an exercise. Supply a source for the transformation of the full circle or line equation under $z\mapsto 1/z$, including the sign of the imaginary-coordinate term.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §3.1, proof of Theorem 3.1.5, equations (3.1)–(3.2), p. 40.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf), version 1.10, §1.1.1, the hint to Exercise 1.1.1, p. 9 (posed as an exercise), for the rectangular coordinates of a nonzero complex number’s reciprocal.
- Pinned Mathlib references: [Real part of a complex reciprocal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L686 "Complex.inv_re"), [Imaginary part of a complex reciprocal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L689 "Complex.inv_im"), [Squared modulus in real coordinates](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Complex/Basic.lean#L516 "Complex.normSq_apply").

## Related topics

- [Unit Inversion sphere Equation](../../../../../Geometry/euclidean-geometry/inversion/inversion-in-spheres-and-moebius-transformations/unit-inversion-sphere-equation.md): the Euclidean unit inversion exchanges the quadratic and constant coefficients without reflecting the imaginary coordinate.
