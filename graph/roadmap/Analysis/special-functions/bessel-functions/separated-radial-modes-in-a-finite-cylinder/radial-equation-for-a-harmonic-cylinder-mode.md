# Radial equation for a harmonic cylinder mode

Let $a,b>0$ and write $(x,y)=(r\cos\theta,r\sin\theta)$. Let $u$ be a nonzero real harmonic function in the solid cylinder $x^2+y^2<a^2$, $0<z<b$, of class $C^2$ in Cartesian coordinates including at the axis. Suppose $u$ is continuous on the closure, with zero values on the caps and prescribed values on the side $r=a$.

For integers $m\ge1$ and $\ell\ge0$, suppose that away from the axis

$$
u(x,y,z)=\sin(m\pi z/b)R(r)\Theta(\theta),
$$

where the factors are real and $\Theta$ is twice differentiable, $2\pi$-periodic and satisfies $-\Theta''=\ell^2\Theta$. Put $\beta=(m\pi/b)^2$. Then $R$ is $C^2$ on $(0,a)$, extends continuously to $[0,a]$ and satisfies

$$
r^2R''(r)+rR'(r)-(\beta r^2+\ell^2)R(r)=0\qquad(0<r<a).
$$

## Depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [A derivative vector at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)

## Proof depends on

- [Recovering a continuous radial factor along one ray](radial-factor-from-a-fixed-ray.md)
- [Harmonic equation in cylindrical coordinates](../../../potential-theory/fundamental-solutions-of-the-laplacian/harmonic-equations-in-space-coordinates/harmonic-equation-in-cylindrical-coordinates.md)
- [Partial derivative as the derivative of a coordinate slice](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv-spec.md)
- [Dirichlet eigenvalues of the Laplacian on the unit interval](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-laplacian-eigenvalue.md): the axial sine mode before rescaling.

## Expansion

Check the source for the separation and the boundary hypotheses. Recover $R$ on a ray with a nonzero angular and axial prefactor before differentiating. Use the cylindrical equation only at positive radius and cancel the fixed prefactor, not the possibly vanishing radial factor.

## Related topics

- [Dirichlet eigenvalues of $-y'' = \lambda y$ on $[0, \pi]$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/dirichlet-eigenvalues-eq-nat-sq.md): the axial spectrum when the sine mode is not given in advance.

## Sources

For the separated radial equation of the harmonic cylinder mode:

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=286), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §8.2.3, cap and lateral data (8.2.11)–(8.2.12), the homogeneous separated Laplace equation, (8.2.13), and its regular radial solution, p. 276; §4.1.2, Proposition 4.1.1, p. 129. See §6.3.1, (6.3.3), p. 219, for the polar Laplacian and Example 4.2.4, p. 133, for the periodic angular factor.
