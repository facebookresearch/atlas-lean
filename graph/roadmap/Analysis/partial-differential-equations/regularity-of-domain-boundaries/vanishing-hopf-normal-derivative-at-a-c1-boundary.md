# A harmonic boundary maximum with zero normal derivative

In the strip $0<x<1$ in the plane, write $x=r\cos\theta$ and $y=r\sin\theta$ with $r>0$ and $-\pi/2<\theta<\pi/2$. Put

$$
u(x,y)=\frac{x\log r+y\theta}{(\log r)^2+\theta^2},
\qquad \Omega=\{(x,y):0<x<1,\ u(x,y)<0\}.
$$

The function $u$ is harmonic in $\Omega$ and extends to the origin with $u(0,0)=0$. Near the origin the boundary is a continuously differentiable graph. At the origin the unit vector perpendicular to the tangent and pointing out of $\Omega$ is $\nu=(-1,0)$. The curvature is unbounded as the boundary approaches the origin, and the interior sphere condition fails there. Every interior value is strictly less than $u(0,0)$, yet $\partial_\nu u(0,0)=-\partial_x u(0,0)=0$.

## Depends on

- [The Euclidean plane](../../potential-theory/harmonic-extension-to-a-half-space/r2.md)
- [Real logarithm](../../special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Is Harmonic On](../../not-yet-classified/amr22-problem3027/is-harmonic-on.md)
- [Interior sphere condition at a boundary point](interior-sphere-condition-at-a-boundary-point.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the local graph near the origin is of class $C^1$.
- [Normal Derivative](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md): evaluate the spatial derivative from the closure in the specified outward direction, in dimension two.
- [Signed curvature](../../../Geometry/differential-geometry/curves-and-surfaces/plane-and-space-curves/hopf-s-umlaufsatz/signed-curvature.md): curvature magnitude on the regular plane curve as it approaches the origin, not a second derivative at the origin.

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md): on the right half-plane, Hunter writes the function as the real part of $z/\log z$.
- [Harmonic functions composed with holomorphic maps are harmonic](../../potential-theory/comp-analytic-at.md): take the harmonic outer function to be the real coordinate projection and the inner function to be $z\mapsto z/\log z$.

## Expansion

Attach the local boundary, curvature and normal-derivative calculations for Hunter’s logarithmic example (§2.3.2, Example 2.20, p. 29).

## Sources

- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), UC Davis, revised June 18, 2014, §2.3.2, Example 2.20, printed p. 29; Definition 2.19 and Lemma 2.21 on the same page give the interior sphere condition and the boundary-point conclusion. For the local outward normal to a boundary chart see §1.10.2, pp. 14–15.

## Related topics

- [Hopf's boundary-point lemma](../weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/hopf-boundary-point-lemma.md)
