# Modified Bessel factor for harmonic side data

For $a,b>0$ let a nonzero real field $u=\sin(m\pi z/b)R(r)\Theta(\theta)$ satisfy $\Delta u=0$ in the cylinder, where $m\ge1$, $\ell\ge0$ are integers and $-\Theta^{\prime\prime}=\ell^2\Theta$ with period $2\pi$. Assume $u$ is $C^2$ in interior Cartesian coordinates through the axis, continuous up to the boundary, zero on the caps and prescribed on the side. Put $\beta=(m\pi/b)^2$. The radial equation and its regular factor are

$$r^2R''+rR'-(\beta r^2+\ell^2)R=0\quad(0<r<a),\qquad R(r)=C I_\ell(\sqrt\beta\,r).$$


## Depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Modified Bessel function of the first kind](../../elementary-transcendental-functions/modified-bessel-functions-of-the-first-kind/modified-bessel-i.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Dirichlet eigenvalues of $-y'' = \lambda y$ on $(0, \pi)$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/dirichlet-eigenvalues-eq-nat-sq.md): rescale the axial interval to $(0,\pi)$ to identify the positive squared frequencies.
- [Dirichlet eigenvalues of the Laplacian on the unit interval](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-laplacian-eigenvalue.md): rescale the unit-interval sine mode to length $b$; the overall nonzero constant is not fixed by the cap conditions.
- [Partial derivative as the derivative of a coordinate slice](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv-spec.md): with $Z''=-\beta Z$ the harmonic equation requires $\Delta_{r,\theta}(R\Theta)=\beta R\Theta$. Substituting the periodic angular equation $\Theta''=-\ell^2\Theta$ into the polar Laplacian gives the negative signs of both terms in (8.2.13).

## Expansion

Attach the regular-at-zero branch of the modified Bessel equation in §8.2.3, (8.2.13) and the paragraph below, p. 276; the series definition identifies the candidate but does not exclude the independent singular solution.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=286), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §8.2.3, cap and lateral data (8.2.11)–(8.2.12), the homogeneous separated Laplace equation, (8.2.13), and its regular radial solution, p. 276; §4.1.2, Proposition 4.1.1, p. 129. See §6.3.1, (6.3.3), p. 219, for the polar Laplacian and Example 4.2.4, p. 133, for the periodic angular factor.
