# Grindrod Fitness Gradient Dispersal

Classical formulation of Grindrod's two-species fitness-gradient dispersal model and its
refinements.

Let $\Omega \subset \mathbb{R}^2$ be a bounded, open, connected, nonempty domain with $C^1$
boundary and outward unit normal $n$: near each boundary point $x$, $\Omega = \{\rho < 0\}$ for
a function $\rho$ that is $C^1$ near $x$, with $\rho(x) = 0$, $\nabla \rho(x) \neq 0$ and
$n(x) = \nabla \rho(x) / |\nabla \rho(x)|$. For species $i = 1, 2$, let $u_i(t, x)$ be the
density, $\varphi_i(t, x)$ the potential and $w_i(t, x)$ the velocity; let $r_i \ge 0$,
$0 < \delta_i < 1$ and $\varepsilon_i \ge 0$; let $A_i(x) \ge 0$ and $d_i(x) \ge 0$ on $\Omega$;
and let $a_1 > 0$ and $b_2 > 0$, with $a_2$ and $b_1$ unrestricted. The fecundity of species
$i$ is $E_i = A_i(x) - a_i u_1 - b_i u_2 - d_i(x)$ and its flux is
$J_i = \delta_i \nabla u_i - u_i w_i$.

Assume that, for every $t > 0$: $u_i(t, \cdot) \ge 0$ on $\overline{\Omega}$; $u_i(t, \cdot)$
and $\varphi_i(t, \cdot)$ are $C^2$ near every point of $\overline{\Omega}$; the velocity
$w_i$ is the gradient $\nabla \varphi_i$ on $\overline{\Omega}$;
$\partial_t u_i = r_i u_i E_i + \delta_i \Delta u_i - \nabla \cdot (u_i w_i)$ and
$-\varepsilon_i \Delta \varphi_i + \varphi_i = E_i$ in $\Omega$; and $n \cdot \nabla u_i = 0$ and
$n \cdot \nabla \varphi_i = 0$ on $\partial \Omega$. Then, for every $t > 0$ and $i = 1, 2$:

1. if $\varepsilon_i > 0$, then $-\varepsilon_i \Delta \varphi_i + \varphi_i = E_i$ in $\Omega$;
2. if $\varepsilon_i = 0$, then $\varphi_i = E_i$ in $\Omega$, and the velocity is the fecundity
   gradient: $E_i(t, \cdot)$ is differentiable in $\Omega$, with $\nabla E_i = w_i$;
3. the flux has zero normal component on the boundary: $n \cdot J_i = 0$ on $\partial \Omega$;
4. if, for a measure $\sigma$ on $\mathbb{R}^2$, the functions $u_i$, $r_i u_i E_i$,
   $\Delta u_i$ and $\nabla \cdot (u_i w_i)$ at time $t$ are integrable on $\Omega$,
   $\frac{d}{dt} \int_\Omega u_i = \int_\Omega \partial_t u_i$ at $t$, and
   $\int_\Omega \nabla \cdot J_i = \int_{\partial \Omega} n \cdot J_i \, d\sigma$, then
   $\frac{d}{dt} \int_\Omega u_i = \int_\Omega r_i u_i E_i$ at $t$;
5. if $A_1 > 0$ on $\Omega$ and $a_1, b_1, b_2 > 0$, the interaction is competition exactly
   when $A_2 > 0$ on $\Omega$ and $a_2 > 0$, intraguild (generalist) predation exactly when
   $A_2 > 0$ on $\Omega$ and $a_2 < 0$, and predator–prey exactly when $A_2 = 0$ on $\Omega$ and
   $a_2 < 0$.

The statement assumes the model equations and asserts their refinements; it asserts neither
existence nor uniqueness of solutions.

## Sources

- L. Kurowski, A. L. Krause, H. Mizuguchi, P. Grindrod, and R. A. Van Gorder, "Two-species migration and clustering in two-dimensional domains", Bulletin of Mathematical Biology 79 (2017), 2302–2333, https://doi.org/10.1007/s11538-017-0331-0 (not read; unverified): the model, Eqs. (5)–(8) (p. 2305); the fecundities, Eq. (9), and the case $\varepsilon_i = 0$ (p. 2306); the Neumann conditions (11), the no-flux identity (12) and the three interaction types (§3, stated there for spatially constant resources (not read; unverified)), p. 2307. Item 4 (population balance) is derived here and is not a result of the source (not read; unverified); the $C^1$ boundary and the $C^2$ regularity are this statement's own conventions.
