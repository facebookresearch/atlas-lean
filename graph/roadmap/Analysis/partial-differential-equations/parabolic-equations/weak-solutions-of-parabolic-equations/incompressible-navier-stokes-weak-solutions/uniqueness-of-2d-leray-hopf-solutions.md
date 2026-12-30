# Uniqueness and energy equality for 2D Leray–Hopf Navier–Stokes solutions

In two spatial dimensions, every Leray–Hopf weak solution of the incompressible Navier–Stokes equations is unique, continuous in time with values in $H$, and satisfies the exact energy equality.

Let $U \subseteq \mathbb{R}^2$ be a bounded open Lipschitz domain, let $\nu > 0$, let $T > 0$, let $u_0 \in H$, and let $f \in L^2(0, T; V')$. Then the Leray–Hopf weak solution $u \in L^\infty(0, T; H) \cap L^2(0, T; V)$ of the 2D incompressible Navier–Stokes equations is unique. Moreover, $u' \in L^2(0, T; V')$, $u \in C([0, T]; H)$, and for every $t \in [0, T]$,

$$
\frac{1}{2} \|u(t)\|_{L^2(U)}^2 + \nu \int_0^t \|\nabla u(s)\|_{L^2(U)}^2\,ds = \frac{1}{2} \|u_0\|_{L^2(U)}^2 + \int_0^t \langle f(s), u(s) \rangle_{V', V}\,ds.
$$

The dimensional dichotomy between $n = 2$ and $n = 3$ arises from Ladyzhenskaya's 2D inequality $\|v\|_{L^4(U)}^2 \le C \|v\|_{L^2(U)} \|\nabla v\|_{L^2(U)}$, which places the convective term in $L^2(0, T; V')$ and allows testing the difference equation $w = u_1 - u_2$ with $w$ itself before applying Gronwall's lemma.

## Depends on

- [Leray–Hopf weak solution of the incompressible Navier–Stokes equations](leray-hopf-weak-solution-of-navier-stokes.md)
- [Divergence-free Sobolev spaces H and V and the Helmholtz–Leray projection](divergence-free-sobolev-spaces-and-helmholtz-projection.md)
- [Bounded Lipschitz domain](../../../elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)

## Proof depends on

- [Global existence of Leray–Hopf weak solutions of the Navier–Stokes equations](existence-of-leray-hopf-weak-solutions-3d.md)
- [The no-slip Navier–Stokes trilinear form in two dimensions](no-slip-trilinear-form.md)
- [Solenoidal Lions–Magenes continuity and energy identity](solenoidal-lions-magenes.md)
- [Stability of planar Leray–Hopf solutions under changes of data](stability-of-2d-leray-hopf-solutions.md)

## Expansion

The remaining result is the momentum balance in $L^2(0,T;V')$ for every planar Leray–Hopf solution, including its integral form against every $v\in V$ and the kinetic energy balance on each closed subinterval of $[0,T]$.

## Sources

- [R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001](https://doi.org/10.1090/chel/343), Chapter III, Section 3.2, Theorem 3.2, pp. 294–296.
