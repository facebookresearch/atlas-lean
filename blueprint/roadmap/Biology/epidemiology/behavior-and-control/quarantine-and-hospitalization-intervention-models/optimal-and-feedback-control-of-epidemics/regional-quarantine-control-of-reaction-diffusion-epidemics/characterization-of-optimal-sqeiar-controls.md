# Characterization of optimal SQEIAR controls

This page concerns the necessary optimality conditions for the regional quarantine and treatment problem in the spatial SQEIAR epidemic model. It asks how optimal controls are expressed through the optimal state and an adjoint state.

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

The diagonal diffusion operator is $Bz = (D_1 \Delta z_1, \dots, D_6 \Delta z_6)$ on $L^2(\Omega)^6$, with domain $D(B) = \{ z \in H^2(\Omega)^6 : \partial_\nu z_i = 0 \text{ on } \partial\Omega,\ i = 1, \dots, 6 \}$, where $H^2(\Omega)$ is the Sobolev space of functions in $L^2(\Omega)$ whose weak derivatives up to order 2 lie in $L^2(\Omega)$. The vector $F = (F_1, \dots, F_6)$ collects the reaction terms, the right-hand sides of the six equations without their diffusion terms $D_i \Delta y_i$. The initial data $y_0 \in D(B)$ are fixed and nonnegative. The state of an admissible $(u,v)$ is the unique nonnegative strong solution $y$ of $\partial_t y = By + F(y)$, $y(0) = y_0$.

The running weights are $\rho_1, \rho_3, \rho_4, \rho_5 \ge 0$ and the control weights are $\sigma_1, \sigma_2 > 0$. The cost of an admissible $(u,v)$ with state $y$ is

$$ \mathcal{J}(y,u,v) = \int_0^\tau \!\! \int_\Omega \Bigl( \rho_1 \chi_{\Omega_n} S + \rho_3 E + \rho_4 A + \rho_5 I \Bigr) dx\, dt + \frac{\sigma_1}{2} \int_0^\tau \!\! \int_\Omega u^2 \, dx\, dt + \frac{\sigma_2}{2} \int_0^\tau \!\! \int_\Omega \chi_{\Omega_n} v^2 \, dx\, dt. $$

An optimal solution is a triple $(y^*, u^*, v^*)$ with the following properties: $(u^*, v^*)$ is admissible, $y^*$ is its state, and $\mathcal{J}(y^*, u^*, v^*) \le \mathcal{J}(y, u, v)$ for every admissible $(u,v)$ with state $y$.

For such a triple, let $H(t,x)$ be the $6 \times 6$ Jacobian matrix $\bigl( \partial F_i / \partial y_j \bigr)_{i,j}$ of the reaction terms with respect to the state, evaluated along $y^*(t,x)$ with the controls $(u^*, v^*)$. Let $H^*$ be its transpose, and let $\rho = (\chi_{\Omega_n} \rho_1, 0, \rho_3, \rho_4, \rho_5, 0)$ be the vector of running weights. The backward system for $P$ carries the homogeneous Neumann boundary conditions built into $D(B)$.

**Theorem.** Let $(y^*, u^*, v^*)$ be an optimal solution, with $y^* = (S^*, Q^*, E^*, A^*, I^*, R^*)$. With the adjoint state $P = (p_1, \dots, p_6)$ solving the backward linearized system $-\partial_t P - BP - H^* P = \rho$, $P(\tau) = 0$, where $B$ is the diagonal diffusion operator, $H$ the Jacobian of the reaction terms along $y^*$ and $\rho$ the vector of running weights,
$$ u^*(t,x) = \max\Bigl( 0, \min\Bigl( 1, \frac{I^*(t,x)\,(p_5 - p_6)(t,x)}{\sigma_1} \Bigr) \Bigr), \qquad v^*(t,x) = \max\Bigl( 0, \min\Bigl( \frac{1}{n}, \frac{S^*(t,x)\,(p_1 - p_2)(t,x)}{\sigma_2} \Bigr) \Bigr) \quad \text{for } x \in \Omega_n. $$
Since $v$ enters the state equations and $\mathcal{J}$ only through $\chi_{\Omega_n} v$, the values of $v^*$ outside $\Omega_n$ are arbitrary in $[0, 1/n]$: restricting the $v^*$ formula to $(0,\tau) \times \Omega_n$ corrects the source's printed "$x \in \Omega$", and an optimal control can be chosen that satisfies it everywhere.

## Expansion

Differentiating the state with respect to the controls gives a linear sensitivity system. Testing it against the adjoint shows that the directional derivative of $\mathcal{J}$ in a direction $(w_1, w_2)$ is $\iint \bigl( (\sigma_1 u^* - I^*(p_5 - p_6)) w_1 + \chi_{\Omega_n} (\sigma_2 v^* - S^*(p_1 - p_2)) w_2 \bigr)$, and nonnegativity over admissible directions yields the projection formulas. Treatment moves mass from $I$ to $R$ and quarantine moves mass from $S$ to $Q$, which is why the adjoint differences $p_5 - p_6$ and $p_1 - p_2$ appear.

## Sources

- Mohammed Elghandouri, Khalil Ezzinbi, Youness Mezzan, "Regional control strategies for a spatiotemporal SQEIAR epidemic model: application to COVID-19", International Journal of Control 98 (2025), 2332–2350, <https://doi.org/10.1080/00207179.2025.2456036>. Published version of arXiv:2410.05426, cited next; locators there refer to the arXiv version.
- Elghandouri Mohammed, Ezzinbi Khalil, Youness Mezzan, "Regional Control Strategies for a Spatiotemporal SQEIAR Epidemic Model: Application to COVID-19", arXiv (2024). Theorem 5.2. <https://doi.org/10.48550/arXiv.2410.05426>
