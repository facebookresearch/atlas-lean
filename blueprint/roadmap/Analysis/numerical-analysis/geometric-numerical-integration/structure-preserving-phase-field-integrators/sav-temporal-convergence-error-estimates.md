# Temporal convergence error estimates for SAV schemes

For sufficiently smooth solutions of the $L^2$ Allen–Cahn and $H^{-1}$ Cahn–Hilliard gradient flows in $d \le 3$ with fixed $\varepsilon > 0$, SAV-BDF1 and SAV-BDF2 achieve optimal $O(\Delta t)$ and $O(\Delta t^2)$ temporal convergence rates in $H^1(\Omega)$ once $\Delta t$ lies below a threshold determined by the exact solution.

Let $d \in \{1, 2, 3\}$, let $\Omega \subset \mathbb{R}^d$ be a smooth bounded domain (or periodic torus), let $\varepsilon > 0$, let $T > 0$, and let $u$ be a smooth solution of the Allen–Cahn or Cahn–Hilliard equation with quartic potential $F(u) = \frac{1}{4}(u^2 - 1)^2$ and $r(t) = \sqrt{E_1(u(t)) + C_0}$ ($C_0 > 0$). Let $(u^n, r^n)$ denote the semi-discrete SAV-BDF1 or SAV-BDF2 approximation (initialized with a second-order first step for BDF2).

Then there exist $\Delta t_0 > 0$ and $C > 0$ (depending on $T$, $\varepsilon$, $\Omega$, and Sobolev norms of the exact solution $u$, but independent of $\Delta t$) such that for every $\Delta t \in (0, \Delta t_0]$ and every $1 \le n \le \lfloor T / \Delta t \rfloor$:

$$
\|u^n - u(t_n)\|_{H^1(\Omega)} + |r^n - r(t_n)| \le C \,(\Delta t)^p,
$$

with $p = 1$ for SAV-BDF1 and $p = 2$ for SAV-BDF2.

## Depends on

- [SAV Crank–Nicolson and SAV-BDF2 unconditional energy stability](sav-crank-nicolson-and-bdf2-energy-stability.md)
- [Energy dissipation, mass conservation, and well-posedness of Allen–Cahn and Cahn–Hilliard equations](../../../partial-differential-equations/weak-solutions-of-parabolic-equations/diffusive-energy/phase-field-gradient-flows/allen-cahn-and-cahn-hilliard-energy-dissipation.md)

## Proof depends on

- [SAV Crank–Nicolson and SAV-BDF2 unconditional energy stability](sav-crank-nicolson-and-bdf2-energy-stability.md)

## Expansion

A complete breakdown of this frontier node should separate the following sub-results:

1. Uniform-in-$n$ a priori $H^1(\Omega)$ stability inherited directly from unconditional SAV modified energy dissipation.
2. Uniform $H^2(\Omega)$ stability via an inductive bootstrap argument using discrete Agmon/Sobolev $H^2(\Omega) \hookrightarrow L^\infty(\Omega)$ embeddings in $d \le 3$ (Shen–Xu 2018, Section 2).
3. Local Lipschitz bounds for the normalized functional derivative $b(u) = E_1'(u)/\sqrt{E_1(u) + C_0}$ on bounded $H^2$ balls.
4. Discrete Gronwall error closure for the coupled $(e_u^n, e_r^n)$ system yielding $O(\Delta t)$ for SAV-BDF1 and $O(\Delta t^2)$ for SAV-BDF2 (Shen–Xu 2018, Theorems 2.1 and 3.1).

## Sources

- [J. Shen and J. Xu, *Convergence and Error Analysis for the Scalar Auxiliary Variable (SAV) Schemes to Gradient Flows*, SIAM J. Numer. Anal. 56(5) (2018), 2895–2912](https://doi.org/10.1137/17m1159968), Sections 2 and 3, Theorems 2.1 and 3.1.
