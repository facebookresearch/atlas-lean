# Radial and vertical oscillations about a circular orbit

Let $\Phi(R,z)$ be a time-independent axisymmetric gravitational potential per unit mass, of class $C^2$ on $J\times(-b,b)$ for an open interval $J\subset(0,\infty)$ and $b>0$. Assume reflection symmetry in $z$ and $\Phi_R(R,0)>0$ on $J$. Write $\Omega(R)=\sqrt{\Phi_R(R,0)/R}$ and $h(R)=R^2\Omega(R)$ for the prograde circular frequency and specific angular momentum.

Fix $r\in J$. The linearization at $R=r$, $z=0$, $\dot R=\dot z=0$ of the fixed-angular-momentum equations

$$
\ddot R=\frac{h(r)^2}{R^3}-\Phi_R(R,z),\qquad
\ddot z=-\Phi_z(R,z)
$$

has the following form for radial and vertical displacements $\xi,\eta$:

$$
\ddot\xi+\kappa^2\xi=0,\qquad \ddot\eta+\Omega_z^2\eta=0,
$$

$$
\kappa^2=4\Omega(r)^2+2r\Omega(r)\Omega'(r)
=\frac{(h^2)'(r)}{r^3},\qquad
\Omega_z^2=\Phi_{zz}(r,0).
$$

Dots denote time derivatives, primes radial derivatives and subscripts on $\Phi$ partial derivatives. The squared frequencies denote signed coefficients, not assumed positive. When $\kappa^2>0$, its positive square root is the radial epicyclic frequency $\kappa$ of the [Lindblad resonance condition](goldreich-tremaine-lindblad-resonant-torque.md). For the point-mass potential $\Phi=-GM/\sqrt{R^2+z^2}$, with gravitational constant $G>0$ and mass $M>0$, both coefficients equal $\Omega(r)^2=GM/r^3$.

## Depends on

- [Coordinate partial derivative](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Radial derivative of the point-mass potential](../../../Physics/classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/has-deriv-at-point-mass-potential.md)

## Proof depends on

- [Symmetry of mixed partials](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)

## Sources

The main result is derived here. The following credits are for definitions and conventions only.

- [G. I. Ogilvie, *Astrophysical fluid dynamics*, arXiv:1604.03835v1 (2016), §2.5, p. 6, (2.10), gravitational field][ogilvie2016afdv1].
- [P. J. Armitage, *Lecture notes on accretion disk physics*, arXiv:2201.07262v1 (2022), §II, (1)–(3), p. 2; §II.E.1, (80), p. 10; §III.A.1, (102), p. 14, circular and epicyclic notation][armitage2022diskv1].

[ogilvie2016afdv1]: https://arxiv.org/abs/1604.03835v1
[armitage2022diskv1]: https://arxiv.org/abs/2201.07262v1
