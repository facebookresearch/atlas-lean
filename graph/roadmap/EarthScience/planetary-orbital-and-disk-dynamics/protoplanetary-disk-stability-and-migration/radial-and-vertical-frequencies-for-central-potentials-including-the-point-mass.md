# Radial and vertical frequencies for central potentials including the point mass

Let $J\subseteq(0,\infty)$ be a nonempty open interval. Let $V:J\to\mathbb R$ be of class $C^2$ with $V'(r)>0$ for every $r\in J$. Consider the central gravitational potential per unit mass

$$
\Phi(R,z)=V\bigl(\sqrt{R^2+z^2}\bigr)
\qquad\text{for } R>0,\ \sqrt{R^2+z^2}\in J.
$$

At radius $r\in J$ put $\Omega(r)=\sqrt{V'(r)/r}$, the prograde circular frequency. In the equations

$$
\ddot R=\frac{H^2}{R^3}-\Phi_R(R,z),\qquad \ddot z=-\Phi_z(R,z),
$$

hold the specific angular momentum $H=r^2\Omega(r)$ fixed. Write $\kappa^2(r)$ and $\Omega_z^2(r)$ for the signed coefficients in the linearized radial and vertical equations $\ddot\xi+\kappa^2(r)\xi=0$ and $\ddot\eta+\Omega_z^2(r)\eta=0$ at $(R,z,\dot R,\dot z)=(r,0,0,0)$. Dots denote time derivatives, primes radial derivatives, and subscripts on $\Phi$ partial derivatives.

For every $r\in J$,

$$
\Omega_z^2(r)=\frac{V'(r)}r=\Omega(r)^2,\qquad
\kappa^2(r)=V''(r)+\frac{3V'(r)}r.
$$

The two coefficients agree at every radius in $J$ if and only if there are constants $A\in\mathbb R$ and $B>0$ such that

$$
V(r)=A-\frac Br\qquad(r\in J).
$$

In particular, for the point-mass potential $\Phi(R,z)=-GM/\sqrt{R^2+z^2}$ with gravitational constant $G>0$ and mass $M>0$,

$$
\kappa^2(r)=\Omega_z^2(r)=\Omega(r)^2=\frac{GM}{r^3}\qquad(r>0).
$$

## Depends on

- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [The fixed-momentum Hessian and planar decoupling of circular orbits](the-fixed-momentum-hessian-and-planar-decoupling-of-circular-orbits.md)
- [Fréchet derivative of a composition](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)
- [Fréchet derivative of a square root](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/geometry-and-regularity-of-first-derivatives/frechet-derivative-of-a-square-root.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Radial derivative GM/r² of the point-mass potential −GM/r](../../../Physics/classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/has-deriv-at-point-mass-potential.md)

## Sources

The main result is derived here. The following credits are for definitions and conventions only.

- [G. I. Ogilvie, *Astrophysical fluid dynamics*, arXiv:1604.03835v1 (2016), §2.5, p. 6, (2.10), gravitational field][ogilvie2016afdv1] (not read; unverified).
- [P. J. Armitage, *Lecture notes on accretion disk physics*, arXiv:2201.07262v1 (2022), §II, (1)–(3), p. 2; §II.E.1, (80), p. 10; §III.A.1, (102), p. 14, circular and epicyclic notation][armitage2022diskv1] (not read; unverified).

[ogilvie2016afdv1]: https://arxiv.org/abs/1604.03835v1
[armitage2022diskv1]: https://arxiv.org/abs/2201.07262v1
