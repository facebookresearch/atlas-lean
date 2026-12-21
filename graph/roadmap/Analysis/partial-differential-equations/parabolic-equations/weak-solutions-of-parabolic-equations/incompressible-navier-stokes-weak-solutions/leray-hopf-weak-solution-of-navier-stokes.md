# Leray–Hopf weak solution of the incompressible Navier–Stokes equations

A Leray–Hopf weak solution of the incompressible Navier–Stokes equations is a divergence-free finite-energy velocity field solving the projected weak momentum equation and obeying the global viscous energy inequality.

Let $U \subseteq \mathbb{R}^n$ ($n \in \{2, 3\}$) be a bounded open Lipschitz domain, let $T > 0$, let viscosity $\nu > 0$, let initial velocity $u_0 \in H$, and let forcing $f \in L^2(0, T; V')$. Define the trilinear convective form

$$
b(u, v, w) = \sum_{i,j=1}^n \int_U u_i (\partial_i v_j) w_j\,dx.
$$

A function $u \in L^\infty(0, T; H) \cap L^2(0, T; V)$ is a Leray–Hopf weak solution of the incompressible Navier–Stokes system on $U \times (0, T)$ if:

1. (**Weak momentum equation**) $u$ is weakly continuous from $[0, T]$ into $H$ with $u(0) = u_0$, and for every $\varphi \in C_c^\infty([0, T); \mathcal{V})$,

$$
-\int_0^T (u(t), \partial_t \varphi(t))_H\,dt + \nu \int_0^T ((u(t), \varphi(t)))_V\,dt + \int_0^T b(u(t), u(t), \varphi(t))\,dt = (u_0, \varphi(0))_H + \int_0^T \langle f(t), \varphi(t) \rangle_{V', V}\,dt;
$$

2. (**Energy inequality**) for almost every $t \in (0, T)$ (and every $t \in [0, T]$ in the weakly continuous representative),

$$
\frac{1}{2} \|u(t)\|_{L^2(U)}^2 + \nu \int_0^t \|\nabla u(s)\|_{L^2(U)}^2\,ds \le \frac{1}{2} \|u_0\|_{L^2(U)}^2 + \int_0^t \langle f(s), u(s) \rangle_{V', V}\,ds.
$$

Pressure is eliminated by testing against divergence-free fields and recovered afterwards by de Rham's theorem.

## Depends on

- [Divergence-free Sobolev spaces H and V and the Helmholtz–Leray projection](divergence-free-sobolev-spaces-and-helmholtz-projection.md)
- [Space-time cylinder](../cylinder.md)
- [Class `L^q(0, T; W^{k,p}(U))`](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-lq-sobolev.md)
- [Bounded Lipschitz domain](../../../elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)

## Proof depends on

- [Divergence-free Sobolev spaces H and V and the Helmholtz–Leray projection](divergence-free-sobolev-spaces-and-helmholtz-projection.md)

## Sources

- [J. Leray, Sur le mouvement d'un liquide visqueux emplissant l'espace, *Acta Math.* 63 (1934), 193–248](https://doi.org/10.1007/BF02547354).
- [E. Hopf, Über die Anfangswertaufgabe für die hydrodynamischen Grundgleichungen, *Math. Nachr.* 4 (1950–1951), 213–231](https://doi.org/10.1002/mana.3210040121).
- [R. Temam, *Navier–Stokes Equations: Theory and Numerical Analysis*, AMS Chelsea, 2001](https://doi.org/10.1090/chel/343), Chapter III, Section 3.1, pp. 280–284.
