# When a unit ball must fit

Consider a bounded solid $V$ including its nonempty connected smooth closed boundary $\Sigma\subset\mathbb R^3$, with both principal curvatures of absolute value at most one. Convexity, axial symmetry, and tight confinement are three different sufficient hypotheses for fitting a unit ball; they are not consequences of the curvature bound.

## Expansion

- If $V$ is convex, it contains a Euclidean ball of radius one. With principal curvatures taken nonnegative on a convex boundary, this is an upper curvature bound of one. Merely requiring signed curvatures to be at most one while allowing an arbitrary normal would not express this hypothesis.
- If $V$ is a body of revolution with connected smooth boundary, it likewise contains a unit ball. The planar inscribed-disc comparison is used on the generating geometry. This concerns a solid and the absolute principal-curvature bound, not the classification of rotational surfaces of zero mean curvature.
- A different sufficient condition, with no convexity assumption, is $\Sigma\subset B(0,2)$, the **open** ball. Then $0$ lies inside $V$ and every segment $[0,p]$ with $|p|=2$ meets $\Sigma$ exactly once. In particular, $V$ is star-shaped with respect to $0$. These intersections give a diffeomorphism $\rho:\{p:|p|=2\}\to\Sigma$. One does not assert an intersection on every arbitrarily short radial segment.
- This radial map does not increase the length of any differentiable path on the radius-two sphere. The argument controls the angle between each radius and the surface normal using the ambient curvature bound on surface geodesics; existence of a smooth radial parametrisation of a star-shaped surface alone gives no such Lipschitz estimate.
- For a boundary point $x$ farthest from the chosen origin, the closed ball having $[0,x]$ as diameter lies in $V$. Its radius is $|x|/2<1$, so one more step is needed to obtain a unit ball. Translate the solid a distance $t<2-|x|$ in the direction of $x$. The translate remains inside the open radius-two ball and the translate of $x$ is still farthest. Apply the diameter-ball statement, translate back and let $t\uparrow 2-|x|$; closedness gives a unit ball in the original solid.
- The unit ball itself shows that the guaranteed radius one in these subclasses cannot be increased uniformly. Without the extra hypotheses, a connected smooth boundary of higher genus can satisfy the identical curvature bound and enclose much less.

## Depends on

- [Inradius and the counterexamples when no additional geometry is assumed](small-inballs.md)
- [Convex sides of embedded boundaries](convex-side.md)
- [Euclidean arclength as the speed integral](../../../Analysis/real-functions/multivariable-calculus/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Sources

- [Petrunin and Zamora Barrera, *What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), Exercises 11.13, 12.8 and 15.19, pp.101, 106 and 130, including all three parts of 15.19; semisolutions pp.196–197 and 201. The planar disc estimate used in the symmetry comparison is Theorem 7.14, pp.69–71.
