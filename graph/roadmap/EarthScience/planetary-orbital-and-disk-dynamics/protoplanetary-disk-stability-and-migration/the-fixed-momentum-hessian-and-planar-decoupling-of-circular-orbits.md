# The fixed-momentum Hessian and planar decoupling of circular orbits

Let $J\subseteq(0,\infty)$ be a nonempty open interval and $b>0$. Let $\Phi(R,z)$ be a time-independent axisymmetric gravitational potential per unit mass, of class $C^2$ on $J\times(-b,b)$. Assume $\Phi(R,-z)=\Phi(R,z)$ throughout this strip and $\Phi_R(R,0)>0$ for all $R\in J$. The prograde circular frequency and specific angular momentum are

$$
\Omega(R)=\sqrt{\frac{\Phi_R(R,0)}{R}},\qquad h(R)=R^2\Omega(R).
$$

For a circular orbit of radius $r\in J$, fix $H=h(r)$ and define the effective potential

$$
U_H(R,z)=\Phi(R,z)+\frac{H^2}{2R^2}.
$$

With $H$ held constant, the gradient and Hessian in the coordinates $(R,z)$ satisfy

$$
\nabla U_H(r,0)=0,\qquad
\nabla^2 U_H(r,0)=
\begin{pmatrix}
\Phi_{RR}(r,0)+3\Phi_R(r,0)/r & 0\\
0 & \Phi_{zz}(r,0)
\end{pmatrix}.
$$

The equations at this fixed specific angular momentum are

$$
\ddot R=\frac{H^2}{R^3}-\Phi_R(R,z),\qquad \ddot z=-\Phi_z(R,z).
$$

Their linearization at $(R,z,\dot R,\dot z)=(r,0,0,0)$ decouples the radial displacement $\xi$ and the vertical displacement $\eta$:

$$
\ddot\xi+\kappa^2\xi=0,\qquad \ddot\eta+\Omega_z^2\eta=0,
$$

where

$$
\kappa^2=\Phi_{RR}(r,0)+\frac{3\Phi_R(r,0)}r
=\frac{(h^2)'(r)}{r^3}=4\Omega(r)^2+2r\Omega(r)\Omega'(r),\qquad
\Omega_z^2=\Phi_{zz}(r,0).
$$

Dots denote time derivatives, subscripts on $\Phi$ denote partial derivatives, and primes differentiate along the family of circular orbits. The squared frequencies are signed coefficients, not assumed positive. When $\kappa^2>0$, its positive square root is the radial epicyclic frequency $\kappa$ in the [Lindblad resonance condition](goldreich-tremaine-lindblad-resonant-torque.md).

## Depends on

- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Gradient of a scalar function](../../../Analysis/real-functions/multivariable-calculus/gradient/gradient-of-a-scalar-function.md)
- [Hessian matrix](../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)

## Proof depends on

- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md), applied locally at the orbit.
- [Fréchet derivative of a square root](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/geometry-and-regularity-of-first-derivatives/frechet-derivative-of-a-square-root.md)
- [Derivative of a product of functions with values in a normed algebra](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)

## Sources

The main result is derived here. The following credits are for definitions and conventions only.

- [G. I. Ogilvie, *Astrophysical fluid dynamics*, arXiv:1604.03835v1 (2016), §2.5, p. 6, (2.10), gravitational field][ogilvie2016afdv1] (not read; unverified).
- [P. J. Armitage, *Lecture notes on accretion disk physics*, arXiv:2201.07262v1 (2022), §II, (1)–(3), p. 2; §II.E.1, (80), p. 10; §III.A.1, (102), p. 14, circular and epicyclic notation][armitage2022diskv1] (not read; unverified).

[ogilvie2016afdv1]: https://arxiv.org/abs/1604.03835v1
[armitage2022diskv1]: https://arxiv.org/abs/2201.07262v1
