# Well-posedness of the spatial SQEIAR model

This page concerns the spatial SQEIAR epidemic model with regional quarantine and treatment controls. It asks whether the reaction-diffusion system has a solution for fixed admissible controls and initial data, how regular that solution is, and how it depends on the controls.

Let $\Omega \subset \mathbb{R}^d$, $d \le 3$, be a bounded connected domain with smooth boundary $\partial\Omega$ and outward unit normal $\nu$. Let $\tau > 0$ and $\Omega_\tau = (0,\tau) \times \Omega$. Let $\omega_1, \dots, \omega_n \subset \Omega$ be disjoint quarantine regions with union $\Omega_n$ and characteristic function $\chi_{\Omega_n}$, which is $1$ on $\Omega_n$ and $0$ elsewhere. The susceptible, quarantined, exposed, asymptomatic, infected and recovered densities $y = (y_1, \dots, y_6) = (S, Q, E, A, I, R)$ satisfy the following system, with homogeneous Neumann boundary conditions $\partial_\nu y_i = 0$ on $(0,\tau) \times \partial\Omega$ and nonnegative initial data $y(0) = y_0$:

$$ \partial_t S = D_1 \Delta S - \Lambda S + \xi R - \chi_{\Omega_n} v S, \qquad \partial_t Q = D_2 \Delta Q + \chi_{\Omega_n} v S, \qquad \partial_t E = D_3 \Delta E - kE + \Lambda S, $$

$$ \partial_t A = D_4 \Delta A - \eta A + (1-z) k E, \qquad \partial_t I = D_5 \Delta I + z k E + (1-p) \eta A - (f + u) I, \qquad \partial_t R = D_6 \Delta R - \xi R + \alpha f I + u I + p \eta A, $$

In this system:

- $\Delta$ is the Laplacian in $x$.
- $\Lambda = \delta E + (1-q) I + \mu A$ is the force of infection, where $\delta > 0$, $1 - q > 0$ and $\mu > 0$ are the reduced transmissibility factors of exposed, infected and asymptomatic contacts.
- $D_i > 0$ are diffusion coefficients.
- The parameters $\eta, p, k, z, \alpha, f, \xi$ lie in $[0,1]$. Exposed individuals become infectious at rate $k$, and a fraction $z$ of them are symptomatic. Asymptomatic individuals leave their class at rate $\eta$, and a fraction $1-p$ of them become infected. Infected individuals leave their class at rate $f$, and a fraction $\alpha$ of them recover.
- $\xi$ is the reinfection (immunity loss) rate.
- The controls are the treatment rate $0 \le u(t,x) \le 1$ and the regional quarantine rate $0 \le v(t,x) \le 1/n$.

A control pair $(u,v)$ is admissible if $u, v \in L^2(\Omega_\tau)$ satisfy these bounds a.e. in $\Omega_\tau$.

Here $H^1(\Omega)$ and $H^2(\Omega)$ are the Sobolev spaces of functions in $L^2(\Omega)$ whose weak derivatives up to order 1, respectively 2, lie in $L^2(\Omega)$. For a Banach space $X$, $L^2(0,\tau; X)$ and $L^\infty(0,\tau; X)$ are the spaces of square-integrable and essentially bounded $X$-valued functions on $(0,\tau)$. $W^{1,2}(0,\tau; L^2(\Omega))$ is the space of absolutely continuous $w : [0,\tau] \to L^2(\Omega)$ with $\partial_t w \in L^2(0,\tau; L^2(\Omega)) = L^2(\Omega_\tau)$. All these spaces carry their usual norms.

The diagonal diffusion operator is $Bz = (D_1 \Delta z_1, \dots, D_6 \Delta z_6)$ on $L^2(\Omega)^6$, with domain $D(B) = \{ z \in H^2(\Omega)^6 : \partial_\nu z_i = 0 \text{ on } \partial\Omega,\ i = 1, \dots, 6 \}$. The vector $F = (F_1, \dots, F_6)$ collects the reaction terms, that is, the right-hand sides of the six equations without their diffusion terms $D_i \Delta y_i$.

A strong solution is a $y$ whose components lie in $W^{1,2}(0,\tau; L^2(\Omega))$, with $y(t) \in D(B)$ for a.e. $t$, $\partial_t y = By + F(y)$ a.e. in $(0,\tau)$, and $y(0) = y_0$. A strong solution is nonnegative if every component is nonnegative.

**Theorem.** For admissible $(u,v)$ and nonnegative initial data in the domain of the diffusion operator, the system has a unique nonnegative strong solution with each component in $W^{1,2}(0,\tau; L^2(\Omega)) \cap L^2(0,\tau; H^2(\Omega)) \cap L^\infty(0,\tau; H^1(\Omega))$, and there is a constant $C > 0$, independent of $(u,v)$, such that $\|\partial_t y_i\|_{L^2(\Omega_\tau)} + \|y_i\|_{L^2(0,\tau; H^2(\Omega))} + \|y_i\|_{L^\infty(0,\tau; H^1(\Omega))} + \|y_i\|_{L^\infty(\Omega_\tau)} \le C$ for every component $y_i$.

## Expansion

The diffusion operator generates a compact contraction semigroup on $L^2(\Omega)^6$. Locally Lipschitz reaction terms give a local mild solution. Positivity and an a priori $L^\infty$ bound then extend it globally and upgrade it to a strong solution.

## Sources

- Mohammed Elghandouri, Khalil Ezzinbi, Youness Mezzan, "Regional control strategies for a spatiotemporal SQEIAR epidemic model: application to COVID-19", International Journal of Control 98 (2025), 2332–2350, <https://doi.org/10.1080/00207179.2025.2456036>. Published version of arXiv:2410.05426, cited next; locators there refer to the arXiv version.
- Elghandouri Mohammed, Ezzinbi Khalil, Youness Mezzan, "Regional Control Strategies for a Spatiotemporal SQEIAR Epidemic Model: Application to COVID-19", arXiv (2024). Theorem 3.2. <https://doi.org/10.48550/arXiv.2410.05426>
