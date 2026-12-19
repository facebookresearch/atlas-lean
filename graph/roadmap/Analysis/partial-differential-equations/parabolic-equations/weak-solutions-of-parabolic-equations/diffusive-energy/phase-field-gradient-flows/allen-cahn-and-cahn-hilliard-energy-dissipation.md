# Energy dissipation, mass conservation, and well-posedness of Allen–Cahn and Cahn–Hilliard equations

For the quartic Ginzburg–Landau potential on a smooth bounded domain in $d \le 3$ with homogeneous Neumann boundary conditions, both the Allen–Cahn and Cahn–Hilliard equations admit unique global solutions whose free energy $E(u(t))$ decreases monotonically, while Cahn–Hilliard also conserves total mass.

Let $d \in \{1, 2, 3\}$, let $\Omega \subset \mathbb{R}^d$ be a bounded open domain with smooth (at least $C^3$) boundary $\partial\Omega$, let $\varepsilon > 0$, let $T > 0$, and take the quartic potential $F(u) = \frac{1}{4}(u^2 - 1)^2$.

**(1) Allen–Cahn global well-posedness and $L^2$ energy dissipation.** For every initial datum $u_0 \in H^1(\Omega)$, the Allen–Cahn equation $u_t = \varepsilon^2 \Delta u + u - u^3$ with $\partial_\nu u = 0$ on $\partial\Omega$ admits a unique global solution $u \in C([0, T]; H^1(\Omega)) \cap L^2(0, T; H^2(\Omega))$ with $u_t \in L^2(0, T; L^2(\Omega))$, satisfying, for almost every $t \in (0, T)$, the exact energy dissipation identity:

$$
\frac{d}{dt} E(u(t)) = -\int_\Omega |u_t(x, t)|^2\,dx = -\int_\Omega |\mu(x, t)|^2\,dx \le 0.
$$

**(2) Cahn–Hilliard global well-posedness, mass conservation, and $H^{-1}$ energy dissipation.** For every initial datum $u_0 \in H^1(\Omega)$, the Cahn–Hilliard equation $u_t = \Delta(-\varepsilon^2 \Delta u + u^3 - u)$ with $\partial_\nu u = \partial_\nu \mu = 0$ on $\partial\Omega$ admits a unique global weak solution $u \in C([0, T]; H^1(\Omega)) \cap L^2(0, T; H^3(\Omega))$ with $u_t \in L^2(0, T; H^1(\Omega)^*)$ (and a unique strong solution in $C([0, T]; H^2(\Omega)) \cap L^2(0, T; H^4(\Omega))$ whenever $u_0 \in H^2(\Omega)$ with $\partial_\nu u_0 = 0$; Temam 1997, Chapter III, Section 4.2; Miranville 2019, Chapter 3; and Elliott–Zheng 1986, Theorem 2.1 in one space dimension). The solution satisfies exact mass conservation for all $t \in [0, T]$ and the energy dissipation identity for almost every $t \in (0, T)$:

$$
\int_\Omega u(x, t)\,dx = \int_\Omega u_0(x)\,dx, \qquad \frac{d}{dt} E(u(t)) = -\int_\Omega |\nabla \mu(x, t)|^2\,dx \le 0.
$$

## Depends on

- [Ginzburg–Landau free energy and phase-field gradient flows](ginzburg-landau-free-energy-and-phase-field-flows.md)
- [The dissipation term is nonpositive](../dissipation-nonpos.md)

## Proof depends on

- [Ginzburg–Landau free energy and phase-field gradient flows](ginzburg-landau-free-energy-and-phase-field-flows.md)
- [The dissipation term is nonpositive](../dissipation-nonpos.md)
- [Parabolic Galerkin energy estimates and existence](../../parabolic-galerkin-regularity-and-semigroups/parabolic-galerkin-energy-estimates-and-existence.md)
- [Weak formulation of linear parabolic IBVP](../../parabolic-galerkin-regularity-and-semigroups/weak-formulation-of-linear-parabolic-ibvp.md)

## Sources

- [R. Temam, *Infinite-Dimensional Dynamical Systems in Mechanics and Physics*, 2nd ed., Springer, 1997](https://doi.org/10.1007/978-1-4612-0645-3), Chapter III, Sections 1 and 4.2.
- [C. M. Elliott and S. Zheng, *On the Cahn–Hilliard equation*, Arch. Ration. Mech. Anal. 96(4) (1986), 339–357](https://doi.org/10.1007/bf00251803), Theorem 2.1.
- [A. Miranville, *The Cahn–Hilliard Equation: Recent Advances and Applications*, CBMS-NSF Regional Conference Series in Applied Mathematics 95, SIAM, 2019](https://doi.org/10.1137/1.9781611975925), Chapter 3.
