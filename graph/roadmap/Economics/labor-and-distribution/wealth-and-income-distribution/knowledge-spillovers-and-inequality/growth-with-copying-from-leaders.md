
# Growth with copying from leaders

Time is discrete. A firm with capital $k$ (an aggregate of physical and human capital) at date $t$ produces $y = A_t(k)\, k$, where the productivity $A_t(k)$ reflects the knowledge it can copy from others.

- **Adjustment costs.** Moving from $k$ to $\tilde k$ next period costs $y\, C(\tilde k/k)$, where $C$ is defined on $(0, \infty)$ with $C' > 0$, $C'' > 0$ and $C(1 - \delta) = 0$ for a depreciation rate $\delta \in (0, 1)$. With a constant interest rate $r$, the value of a firm is

    $$v_t(k) = \max_{\tilde k} \Bigl\{\bigl[1 - C(\tilde k/k)\bigr] A_t(k)\, k + \frac{1}{1 + r}\, v_{t+1}(\tilde k)\Bigr\},$$

    and $\varepsilon_t(k) = |k A_t'(k)/A_t(k)|$ is the elasticity of access.

- **Consumers.** A representative consumer maximizes $\sum_{t \ge 0} \rho^t c_t^{1 - \gamma}/(1 - \gamma)$, with $\rho < 1$ and $\gamma > 0$, so that consumption growing at the constant factor $x_c$ requires $1 + r = x_c^\gamma/\rho$.
- **Access to knowledge.** Let $K_t$ be the supremum of capital across firms, $H_t$ the distribution function of $z = k/K_t$ across firms and $h_t$ its density. For $k \le K_t$,

    $$A_t(k) = \Bigl[K_t \Bigl(1 + \int_{k/K_t}^1 \alpha(z)\, h_t(z)\, dz\Bigr)\Bigr]^\beta,$$

    where $\beta > 0$ measures the strength of the spillover and $\alpha \colon (0, 1] \to (0, \infty)$ is continuous and bounded, with $\alpha_{\max} = \sup \alpha$.

- **Steady-state growth.** For growth factors $x > 0$ with $C(x) < 1$, let

    $$\Psi(x) = \Bigl[\frac1\rho\, x^{(1 + \beta)(\gamma - 1)} - 1\Bigr]\, \frac{x\, C'(x)}{1 - C(x)}.$$

- **Equilibrium.** A steady-state *equilibrium* consists of scalars $x > 1 - \delta$, $z_m \in [0, 1]$ and $\varepsilon \in [0, 1)$ and a density $h$ on $[0, 1]$ such that every firm's capital grows by the factor $x$, $1 - \varepsilon = \Psi(x)$,

    $$h(z) = \frac{\varepsilon\, z^{-1 - \varepsilon/\beta}}{\beta\, \alpha(z)} \quad (z_m \le z \le 1), \qquad h(z) = 0 \quad (z < z_m), \qquad \int_{z_m}^1 h(z)\, dz = 1.$$

    For $p \in [0, 1)$, the *$p$-th percentile* $z^p$ of the equilibrium distribution solves $\int_{z^p}^1 h(s)\, ds = 1 - p$, so $z^0 = z_m$; a lower $z^p$ means that the firm at that percentile is further behind the leaders.

## Depends on

None: the model is stated directly; it uses no other page of the graph.

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- J. Eeckhout and B. Jovanovic, "Knowledge spillovers and inequality", *American Economic Review* 92(5):1290–1307, 2002, <https://doi.org/10.1257/000282802762024511> (version read: the typeset journal article): Section I (production (1), adjustment costs, the firm's problem (2), the elasticity (5) and the consumer's problem (9)), Section II (the access function (11)), and Section III (the steady state (13)–(15), Definition 1 with (19) and (20), and the percentiles (22)). The source assumes $\alpha \ge 0$; this page assumes $\alpha$ positive, continuous and bounded.
