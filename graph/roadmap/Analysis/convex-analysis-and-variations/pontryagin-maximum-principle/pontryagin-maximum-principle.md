# Pontryagin maximum principle

Let $U \subseteq \mathbb{R}^r$ be a nonempty set of control values, and let $f : [t_0, t_1] \times \mathbb{R}^n \times U \to \mathbb{R}^n$, $f_0$ and $h_1, \dots, h_q$ be functions from $[t_0, t_1] \times \mathbb{R}^n \times U$ to $\mathbb{R}$ that are continuous and have partial derivatives in $x$ that are continuous on $[t_0, t_1] \times \mathbb{R}^n \times U$. An *admissible pair* is a piecewise continuous control $u : [t_0, t_1] \to U$ together with a continuous, piecewise continuously differentiable state $x : [t_0, t_1] \to \mathbb{R}^n$ such that $\dot x(t) = f(t, x(t), u(t))$ wherever $u$ is continuous, $x(t_0) = x^0$, and

$$
x_i(t_1) = x_i^1 \; (1 \le i \le l), \qquad x_i(t_1) \ge x_i^1 \; (l < i \le k), \qquad x_i(t_1) \text{ free } (k < i \le n),
$$

and that satisfies the *integral constraints*

$$
\int_{t_0}^{t_1} h_j(t, x, u) \, dt = c_j \; (1 \le j \le q_1), \qquad \int_{t_0}^{t_1} h_j(t, x, u) \, dt \le c_j \; (q_1 < j \le q).
$$

1. **Finite horizon with integral constraints.** If an admissible pair $(x^*, u^*)$ maximizes $\int_{t_0}^{t_1} f_0(t, x, u) \, dt$ among all admissible pairs, then there are a number $\lambda_0 \in \lbrace 0, 1 \rbrace$, constants $\mu_1, \dots, \mu_q$ with $\mu_j \ge 0$ and $\mu_j \big(\int_{t_0}^{t_1} h_j(t, x^*, u^*) \, dt - c_j\big) = 0$ for $q_1 < j \le q$, and a continuous, piecewise continuously differentiable function $p : [t_0, t_1] \to \mathbb{R}^n$ with $(\lambda_0, \mu_1, \dots, \mu_q, p(t)) \ne 0$ for every $t$, such that, with the Hamiltonian

    $$
    H(t, x, u, p) = \lambda_0 f_0(t, x, u) - \sum_{j=1}^{q} \mu_j h_j(t, x, u) + p \cdot f(t, x, u),
    $$

    - $u^*(t)$ maximizes $H(t, x^*(t), u, p(t))$ over $u \in U$ at every point of continuity of $u^*$;
    - $\dot p(t) = -H_x(t, x^*(t), u^*(t), p(t))$ at every point of continuity of $u^*$;
    - $p_i(t_1) \ge 0$, with $p_i(t_1) = 0$ if $x_i^*(t_1) > x_i^1$, for $l < i \le k$, and $p_i(t_1) = 0$ for $k < i \le n$.

2. **Infinite horizon, current-value form.** Let the horizon be $[t_0, \infty)$, with no integral constraints and no terminal conditions, let $f$ and $f_0^c$ be functions of $(x, u)$ alone with the regularity above, and let $f_0(t, x, u) = e^{-\rho t} f_0^c(x, u)$ with $\rho \in \mathbb{R}$. Call an admissible pair $(x^*, u^*)$ on $[t_0, \infty)$ *overtaking optimal* if for every admissible pair $(x, u)$ and every $\varepsilon > 0$ there is $T_0$ such that $\int_{t_0}^{T} f_0(t, x, u) \, dt \le \int_{t_0}^{T} f_0(t, x^*, u^*) \, dt + \varepsilon$ for every $T \ge T_0$. If $(x^*, u^*)$ is overtaking optimal, then there are $\lambda_0 \in \lbrace 0, 1 \rbrace$ and a continuous, piecewise continuously differentiable function $\nu : [t_0, \infty) \to \mathbb{R}^n$ with $(\lambda_0, \nu(t)) \ne 0$ for every $t$ such that, with the current-value Hamiltonian

    $$
    H^c(x, u, \nu) = \lambda_0 f_0^c(x, u) + \nu \cdot f(x, u),
    $$

    $u^*(t)$ maximizes $H^c(x^*(t), u, \nu(t))$ over $u \in U$ and $\dot \nu(t) = \rho \, \nu(t) - H^c_x(x^*(t), u^*(t), \nu(t))$ at every point of continuity of $u^*$. No transversality condition at infinity holds in general.

## Expansion

1. **Integral constraints as endpoint constraints.** Adjoin states $y_j$ with $\dot y_j = h_j(t, x, u)$ and $y_j(t_0) = 0$; the integral constraints become the endpoint constraints $y_j(t_1) = c_j$ or $y_j(t_1) \le c_j$. Since no right-hand side depends on $y$, the costates of the $y_j$ are constant, and setting $\mu_j$ equal to minus these constants turns the maximum principle with endpoint constraints into part 1, the endpoint conditions on the $y_j$ giving the signs and complementary slackness of the $\mu_j$.
2. **Finite horizon with endpoint constraints.** Prove the maximum principle for fixed $t_0, t_1$ with endpoint constraints by needle variations of the control and a separation argument for the cone of attainable endpoint variations, as Pontryagin, Boltyanskii, Gamkrelidze and Mishchenko do.
3. **Infinite horizon.** Following Halkin (1974), apply the finite-horizon principle on $[t_0, T]$ with the terminal state fixed at $x^*(T)$, normalize the multipliers, and let $T \to \infty$ along a subsequence; the limit gives part 2 for the present-value costate $p$, and $\nu(t) = e^{\rho t} p(t)$ gives the current-value form, since then $\dot \nu = \rho \nu + e^{\rho t} \dot p$ and $H = e^{-\rho t} H^c$.

## Sources

- L. S. Pontryagin, V. G. Boltyanskii, R. V. Gamkrelidze and E. F. Mishchenko, *The Mathematical Theory of Optimal Processes*, translated by K. N. Trirogoff, edited by L. W. Neustadt, Interscience, New York, 1962.
- Hubert Halkin, "Necessary Conditions for Optimal Control Problems with Infinite Horizons", *Econometrica* 42(2):267–272, 1974, for the infinite-horizon principle and the failure of transversality at infinity.
- Atle Seierstad and Knut Sydsæter, *Optimal Control Theory with Economic Applications*, North-Holland, Amsterdam, 1987; Chapter 3 for infinite horizons.
