# Global existence of Leray–Hopf weak solutions of the Navier–Stokes equations

In dimensions two and three, the incompressible Navier–Stokes initial-boundary-value problem admits a global-in-time Leray–Hopf weak solution for arbitrary finite-energy initial data and square-integrable dual forcing.

Let $U \subseteq \mathbb{R}^n$ ($n \in \{2, 3\}$) be a bounded open Lipschitz domain, let $\nu > 0$, let $T > 0$, let $u_0 \in H$, and let $f \in L^2(0, T; V')$. Then there exists at least one Leray–Hopf weak solution $u \in L^\infty(0, T; H) \cap L^2(0, T; V)$ of the incompressible Navier–Stokes equations on $U \times (0, T)$ with $u(0) = u_0$. Furthermore, for $n = 3$, the weak time derivative satisfies $u' \in L^{4/3}(0, T; V')$ (for $n = 2$, $u' \in L^2(0, T; V')$).

For forced three-dimensional Navier–Stokes equations on $\mathbb{R}^3$, nonuniqueness of Leray–Hopf weak solutions is known (Albritton–Brué–Colombo 2022), whereas global uniqueness and smoothness for the unforced ($f = 0$) 3D problem remain open.

## Depends on

- [Leray–Hopf weak solution of the incompressible Navier–Stokes equations](leray-hopf-weak-solution-of-navier-stokes.md)
- [Divergence-free Sobolev spaces H and V and the Helmholtz–Leray projection](divergence-free-sobolev-spaces-and-helmholtz-projection.md)
- [Bounded Lipschitz domain](../../regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)

## Proof depends on

- [Leray–Hopf weak solution of the incompressible Navier–Stokes equations](leray-hopf-weak-solution-of-navier-stokes.md)
- [Aubin–Lions–Simon compactness theorem](../parabolic-galerkin-regularity-and-semigroups/aubin-lions-simon-compactness.md)
- [Lions–Magenes continuity and energy identity for Bochner–Sobolev spaces](../parabolic-galerkin-regularity-and-semigroups/bochner-sobolev-lions-magenes-continuity.md)

## Expansion

A complete decomposition requires separate pages for: (1) antisymmetry $b(u, v, v) = 0$ and Sobolev continuity bounds for the trilinear convective form $b(u, v, w)$ in 2D and 3D; (2) the Stokes operator eigenbasis of $V$ and finite-dimensional Faedo–Galerkin ODE systems $u_m$; (3) uniform energy bounds in $L^\infty(0, T; H) \cap L^2(0, T; V)$ and dual time-derivative bounds in $L^{4/3}(0, T; V')$; (4) strong $L^2(0, T; H)$ compactness via the Aubin–Lions–Simon theorem to pass to the limit in the quadratic nonlinearity $b(u_m, u_m, \varphi)$; and (5) weak lower semicontinuity of the Dirichlet energy yielding the Leray–Hopf energy inequality.

## Sources

- [J. Leray, Sur le mouvement d'un liquide visqueux emplissant l'espace, *Acta Math.* 63 (1934), 193–248](https://doi.org/10.1007/BF02547354).
- [E. Hopf, Über die Anfangswertaufgabe für die hydrodynamischen Grundgleichungen, *Math. Nachr.* 4 (1950–1951), 213–231](https://doi.org/10.1002/mana.3210040121).
- [R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001](https://doi.org/10.1090/chel/343), Chapter III, Section 3.1, Theorem 3.1, pp. 282–293.
- [D. Albritton, E. Brué, and M. Colombo, Non-uniqueness of Leray solutions of the forced Navier–Stokes equations, *Ann. of Math.* 196 (2022), 415–455](https://doi.org/10.4007/annals.2022.196.1.3).
