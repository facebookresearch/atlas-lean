# A harmonic boundary maximum with zero normal derivative

In the strip $0<x<1$ in the plane, write $x=r\cos\theta$ and $y=r\sin\theta$ with $r>0$ and $-\pi/2<\theta<\pi/2$. Put

$$
u(x,y)=\frac{x\log r+y\theta}{(\log r)^2+\theta^2},
\qquad \Omega=\{(x,y):0<x<1,\ u(x,y)<0\}.
$$

The function $u$ is harmonic in $\Omega$ and has boundary value $u(0,0)=0$. Near the origin $\partial\Omega$ is $C^1$, with outward unit normal $\nu=(-1,0)$ at the origin. The boundary curvature becomes unbounded there and no interior disk touches the origin. Although $u$ is strictly smaller throughout $\Omega$ than at the origin, its outward normal derivative satisfies $\partial_\nu u(0,0)=-\partial_x u(0,0)=0$.

## Depends on

- [The Euclidean plane](../../potential-theory/harmonic-extension-to-a-half-space/r2.md)
- [Real logarithm](../../special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Is Harmonic On](../../not-yet-classified/amr22-problem3027/is-harmonic-on.md)
- [Interior sphere condition at a boundary point](interior-sphere-condition-at-a-boundary-point.md)
- [Has C1 Boundary With Normal](../../../Physics/fields-electromagnetism/electrostatics/has-c1-boundary-with-normal.md): the local boundary regularity near the origin.
- [Is Outward Unit Normal](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md)
- [Normal Derivative](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)
- [Curvature of a space curve](../../../Geometry/differential-geometry/curves-and-surfaces/plane-and-space-curves/f-ry-milnor-theorem/curvature.md): curvature magnitude for the boundary viewed as a plane curve.

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md): on the right half-plane, Hunter writes the function as the real part of $z/\log z$.

## Expansion

Attach the boundary and derivative calculations for the logarithmic example and the harmonicity of the real part of its holomorphic quotient in Hunter, §2.3.2, Example 2.20, p. 29.

## Sources

- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), UC Davis, revised June 18, 2014, §2.3.2, Example 2.20, printed p. 29; Definition 2.19 and Lemma 2.21 on the same page give the interior sphere condition and the boundary-point conclusion.

## Related topics

- [Hopf's boundary-point lemma](../weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/hopf-boundary-point-lemma.md)
