# Gateaux differentiability of SQEIAR states

This page concerns how the state of the spatial SQEIAR epidemic model responds to small changes in the regional quarantine and treatment controls near an optimal control. This is the first step in deriving necessary optimality conditions.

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

Here $H^1(\Omega)$ and $H^2(\Omega)$ are the Sobolev spaces of functions in $L^2(\Omega)$ whose weak derivatives up to order 1, respectively 2, lie in $L^2(\Omega)$. For a Banach space $X$, $L^2(0,\tau; X)$ and $L^\infty(0,\tau; X)$ are the spaces of square-integrable and essentially bounded $X$-valued functions on $(0,\tau)$. $W^{1,2}(0,\tau; L^2(\Omega))$ is the space of absolutely continuous $w : [0,\tau] \to L^2(\Omega)$ with $\partial_t w \in L^2(\Omega_\tau)$.

The diagonal diffusion operator is $Bz = (D_1 \Delta z_1, \dots, D_6 \Delta z_6)$ on $L^2(\Omega)^6$, with domain $D(B) = \{ z \in H^2(\Omega)^6 : \partial_\nu z_i = 0 \text{ on } \partial\Omega,\ i = 1, \dots, 6 \}$. The vector $F$ collects the reaction terms, the right-hand sides of the six equations without their diffusion terms. The initial data $y_0 \in D(B)$ are fixed and nonnegative. The state of an admissible $(u,v)$ is the unique nonnegative strong solution $y = y(u,v)$ of $\partial_t y = By + F(y)$, $y(0) = y_0$, which has components in $W^{1,2}(0,\tau; L^2(\Omega)) \cap L^2(0,\tau; H^2(\Omega)) \cap L^\infty(0,\tau; H^1(\Omega))$.

The control-to-state map sends each admissible $(u,v)$ to its state $y(u,v)$ in this space. This map is Gateaux differentiable at an admissible $w^*$ if the directional derivative $\lim_{\epsilon \to 0^+} \bigl( y(w^* + \epsilon w) - y(w^*) \bigr)/\epsilon$ exists for every direction $w$ with $w^* + \epsilon w$ admissible for small $\epsilon > 0$.

The running weights are $\rho_1, \rho_3, \rho_4, \rho_5 \ge 0$ and the control weights are $\sigma_1, \sigma_2 > 0$. The cost of an admissible $(u,v)$ with state $y$ is

$$ \mathcal{J}(y,u,v) = \int_0^\tau \!\! \int_\Omega \Bigl( \rho_1 \chi_{\Omega_n} S + \rho_3 E + \rho_4 A + \rho_5 I \Bigr) dx\, dt + \frac{\sigma_1}{2} \int_0^\tau \!\! \int_\Omega u^2 \, dx\, dt + \frac{\sigma_2}{2} \int_0^\tau \!\! \int_\Omega \chi_{\Omega_n} v^2 \, dx\, dt. $$

An optimal solution is a triple $(y^*, u^*, v^*)$ with the following properties: $(u^*, v^*)$ is admissible, $y^*$ is its state, and $\mathcal{J}(y^*, u^*, v^*) \le \mathcal{J}(y, u, v)$ for every admissible $(u,v)$ with state $y$.

**Theorem.** Let $(y^*, u^*, v^*)$ be an optimal solution. The control-to-state map is Gateaux differentiable at $(u^*, v^*)$.

## Expansion

Differentiating the state with respect to the controls gives a linear sensitivity system.

## Sources

- Mohammed Elghandouri, Khalil Ezzinbi, Youness Mezzan, "Regional control strategies for a spatiotemporal SQEIAR epidemic model: application to COVID-19", International Journal of Control 98 (2025), 2332–2350, <https://doi.org/10.1080/00207179.2025.2456036>. Published version of arXiv:2410.05426, cited next; locators there refer to the arXiv version.
- Elghandouri Mohammed, Ezzinbi Khalil, Youness Mezzan, "Regional Control Strategies for a Spatiotemporal SQEIAR Epidemic Model: Application to COVID-19", arXiv (2024). Theorem 5.1. <https://doi.org/10.48550/arXiv.2410.05426>
