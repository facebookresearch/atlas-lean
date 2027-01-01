# Ordinary Bessel side condition for a cylinder mode

Fix $a,b>0$, real $\omega$, and integers $m\ge1$, $\ell\ge0$. Let $u=\sin(m\pi z/b)R(r)\Theta(\theta)$ be a nonzero real solution of $-\Delta u=\omega^2u$ in the cylinder, $C^2$ in interior Cartesian coordinates through the axis, continuous on the closure and zero on the caps and side. Take $\Theta$ to be $2\pi$-periodic with $-\Theta^{\prime\prime}=\ell^2\Theta$. Then $\lambda=\omega^2-(m\pi/b)^2>0$, and $R$ is proportional to $J_\ell(\sqrt\lambda r)$, with

$$r^2R''+rR'+(\lambda r^2-\ell^2)R=0\quad(0<r<a),\qquad J_\ell(a\sqrt\lambda)=0.$$

The zero condition comes from the homogeneous side data; the axis selects the regular solution instead of imposing another Dirichlet condition.

## Depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Bessel function of the first kind](../bessel-j.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Axial separation energy in the Dirichlet cylinder](axial-separation-energy-in-the-dirichlet-cylinder.md): use the transverse energy after subtracting the axial eigenvalue from the Helmholtz energy.
- [Partial derivative as the derivative of a coordinate slice](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv-spec.md): in the polar Laplacian (6.3.3), substitute $v=R\Theta$ and $\Theta''=-\ell^2\Theta$. At a nonzero angle factor this gives the radial equation on $0<r<a$; a nonzero radial multiple must vanish on the side because $v(a,\theta)=0$ at every angle.
- [Weak maximum principle for subharmonic functions](../../../potential-theory/maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-laplaci.md): to verify the stated exclusion of $\lambda\le0$, apply the principle on the Cartesian disk to $|v|^2$. Its boundary value is zero and $\Delta |v|^2=2|\nabla v|^2-2\lambda |v|^2\ge0$, so $v=0$, a contradiction. The axis is interior to this disk.
- [Integer-order Bessel functions of the first kind are entire](../../elementary-transcendental-functions/integer-order-bessel-functions-are-entire.md)
- [General solution of Bessel’s equation at integer order](../integer-order-general-solution.md)

## Expansion

Attach the classification at the axis in §8.2.1, pp. 274–275: at positive transverse energy the regular radial branch of integer order is proportional to $J_\ell(\sqrt\lambda\,r)$, whereas the independent second-kind branch is singular.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=284), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §8.2.1, (8.2.2)–(8.2.5), pp. 274–275, and §8.2.2, (8.2.7)–(8.2.9), its return to (8.2.4) and the assertion excluding nonpositive transverse energy, p. 275. The positivity assertion precedes Exercise 8.2.1; details are posed as an exercise in Exercise 8.2.1, p. 275. For the polar operator and the periodic angular modes see §6.3.1, (6.3.3), p. 219, and Example 4.2.4, (4.2.13)–(4.2.20), p. 133, with period $2\pi$.
