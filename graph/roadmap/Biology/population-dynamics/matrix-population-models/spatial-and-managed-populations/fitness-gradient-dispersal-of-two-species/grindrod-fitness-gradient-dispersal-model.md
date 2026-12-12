# Grindrod's two-species fitness-gradient dispersal model

Two populations with densities $u_1, u_2 \ge 0$ disperse randomly and also advect along a velocity $w_i$ that follows the gradient of a smoothed fecundity (projected net reproduction rate). Let $\Omega \subset \mathbb{R}^2$ be a bounded, open, connected, nonempty domain with $C^1$ boundary and outward unit normal $n$: near each boundary point $x$, $\Omega = \{\rho < 0\}$ for a function $\rho$ that is $C^1$ near $x$, with $\rho(x) = 0$, $\nabla\rho(x) \ne 0$ and $n(x) = \nabla\rho(x)/|\nabla\rho(x)|$. For $i = 1, 2$ let $u_i(t, x)$ be the density, $\phi_i(t, x)$ the potential and $w_i(t, x)$ the velocity of species $i$, with $r_i \ge 0$, $\delta_i \in (0,1)$, $\varepsilon_i \ge 0$, and with linear fecundities

$$
E_1 = A_1(x) - a_1 u_1 - b_1 u_2 - d_1(x), \qquad E_2 = A_2(x) - a_2 u_1 - b_2 u_2 - d_2(x).
$$

Here $A_i \ge 0$ on $\Omega$ measures resource exploitation, $a_1, b_2 > 0$ are intraspecific crowding coefficients, $a_2, b_1$ are interspecific coefficients, with no sign restriction, and $d_i \ge 0$ on $\Omega$ are hazards. The flux of species $i$ is $J_i = \delta_i \nabla u_i - u_i w_i$.

Assume that for every $t > 0$: $u_i(t, \cdot) \ge 0$ on $\overline\Omega$; $u_i(t, \cdot)$ and $\phi_i(t, \cdot)$ are $C^2$ near every point of $\overline\Omega$; the velocity is the potential flow $w_i = \nabla\phi_i$ on $\overline\Omega$;

$$
\partial_t u_i = r_i u_i E_i + \delta_i \Delta u_i - \nabla \cdot (u_i w_i),
\qquad
-\varepsilon_i \Delta \phi_i + \phi_i = E_i
$$

in $\Omega$; and the Neumann conditions $n \cdot \nabla u_i = n \cdot \nabla \phi_i = 0$ hold on $\partial \Omega$. Then, for every $t > 0$ and $i = 1, 2$:

1. if $\varepsilon_i > 0$, then $-\varepsilon_i \Delta \phi_i + \phi_i = E_i$ in $\Omega$: the potential smooths the fecundity;
2. if $\varepsilon_i = 0$, then $\phi_i = E_i$ in $\Omega$, and the velocity is the fecundity gradient: $E_i(t, \cdot)$ is differentiable in $\Omega$, with $w_i = \nabla E_i$;
3. the no-flux condition holds: $n \cdot (\delta_i \nabla u_i - u_i w_i) = 0$ on $\partial \Omega$;
4. if, for a measure $\sigma$ on $\mathbb R^2$, the functions $u_i$, $r_i u_i E_i$, $\Delta u_i$ and $\nabla \cdot (u_i w_i)$ at time $t$ are integrable on $\Omega$, $\frac{d}{dt}\int_\Omega u_i = \int_\Omega \partial_t u_i$ at $t$, and $\int_\Omega \nabla \cdot J_i = \int_{\partial\Omega} n \cdot J_i\,d\sigma$, then $\frac{d}{dt}\int_\Omega u_i = \int_\Omega r_i u_i E_i$ at $t$: the total population changes only through the reaction terms;
5. if $A_1 > 0$ on $\Omega$ and $a_1, b_1, b_2 > 0$, the sign pattern of the remaining parameters gives three interaction types:
    - competition: $A_2 > 0$ on $\Omega$ and $a_2 > 0$;
    - generalist predator–prey (intraguild predation): $A_2 > 0$ on $\Omega$ and $a_2 < 0$;
    - predator–prey: $A_2 = 0$ on $\Omega$ and $a_2 < 0$.

The statement asserts neither existence nor uniqueness of solutions.

## Sources

- L. Kurowski, A. L. Krause, H. Mizuguchi, P. Grindrod, and R. A. Van Gorder, "Two-species migration and clustering in two-dimensional domains", Bulletin of Mathematical Biology 79 (2017), 2302–2333, https://doi.org/10.1007/s11538-017-0331-0: the model, Eqs. (5)–(8) (p. 2305); the fecundities, Eq. (9), and the case $\varepsilon_i = 0$ (p. 2306); the Neumann conditions (11), the no-flux identity (12) and the three interaction types (§3, stated there for spatially constant resources), p. 2307. Item 4 (population balance) is derived here and is not a result of the source; the $C^1$ boundary and the $C^2$ regularity are this statement's own conventions.
