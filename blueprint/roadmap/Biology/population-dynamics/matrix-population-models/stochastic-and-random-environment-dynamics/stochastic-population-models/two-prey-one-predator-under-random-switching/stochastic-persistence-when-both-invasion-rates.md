# Stochastic persistence when both invasion rates are positive

Two prey species and one predator interact, and predation switches at random between two environments. This page asks when all three species persist. The condition is stated through the invasion rates of each missing prey against the stationary predator-prey community on the opposite boundary face.

**Model.** Prey $X_1, X_2$ and predator $X_3$ follow

$$
\dot X_i = X_i f_i(\mathbf{X}, \xi(t)), \qquad
f_1 = r - x_1 - b_1 x_2 - c_1(j) x_3, \quad
f_2 = r - x_2 - b_2 x_1 - c_2(j) x_3, \quad
f_3 = e_1(j) x_1 + e_2(j) x_2 - d,
$$

where $\mathbf{X} = (X_1, X_2, X_3)$ and $f_i = f_i(\mathbf{x}, j)$ is evaluated at $\mathbf{x} = (x_1, x_2, x_3) \in [0, \infty)^3$ and environment $j \in S$. Here $\xi(t) \in S = \{1, 2\}$ is an irreducible continuous-time Markov chain (environmental state) with stationary law $\pi = (\pi_1, \pi_2)$. Only the predation coefficients $c_i(j) > 0$ and conversion efficiencies $e_i(j) > 0$ depend on the state, and $r, d, b_1, b_2 > 0$. Assume throughout:

- (i) $b_1 < 1$ and $b_2 < 1$;
- (ii) $r\sum_{j\in S} e_i(j)\pi_j > d$ for $i = 1, 2$;
- (iii) $c_1(i)e_1(j) - c_1(j)e_1(i) \ne 0$ for some $i, j \in S$;
- (iv) $c_2(i)e_2(j) - c_2(j)e_2(i) \ne 0$ for some $i, j \in S$.

By (i) the two prey would coexist without the predator. By (ii) the predator can invade either prey at its carrying capacity $r$.

**Boundary measures and invasion rates.** An invariant probability measure of $(\mathbf{X}, \xi)$ is a probability measure on $[0, \infty)^3 \times S$ such that, if $(\mathbf{X}(0), \xi(0))$ has that law, then $(\mathbf{X}(t), \xi(t))$ has the same law for every $t \ge 0$. Let $\mu_{13}$ be the unique invariant probability measure carried by $\{x_1, x_3 > 0, x_2 = 0\} \times \{1, 2\}$ (prey 2 absent). Let $\mu_{23}$ be the unique one carried by $\{x_2, x_3 > 0, x_1 = 0\} \times \{1, 2\}$ (prey 1 absent). Here $\mu_{13}(dx_1, dx_3, j)$ is the part of $\mu_{13}$ in environment $j$, written in the face coordinates $(x_1, x_3)$, and $\mu_{23}(dx_2, dx_3, j)$ is defined in the same way. Define the invasion rates of the missing prey

$$
\lambda_2(\mu_{13}) = \int \sum_j \bigl(r - b_2 x_1 - c_2(j) x_3\bigr)\, \mu_{13}(dx_1, dx_3, j), \qquad
\lambda_1(\mu_{23}) = \int \sum_j \bigl(r - b_1 x_2 - c_1(j) x_3\bigr)\, \mu_{23}(dx_2, dx_3, j).
$$

**Further notation.** $\mathbb{P}_{\mathbf{x}}$ is the probability for the process started at $\mathbf{X}(0) = \mathbf{x} \in (0, \infty)^3$. Let $K$ be a compact set that every nonnegative solution eventually enters and never leaves, and let $K^\circ = K \cap (0, \infty)^3$. For $\ell \in S$, let $F_\ell(\mathbf{x}) = (x_1 f_1(\mathbf{x}, \ell), x_2 f_2(\mathbf{x}, \ell), x_3 f_3(\mathbf{x}, \ell))$ be the vector field of environment $\ell$, and let $[F, G]$ be the Lie bracket of vector fields $F$ and $G$. Put $\mathcal{G}_0 = \{F_\ell - F_m : \ell \ne m \in S\}$ and $\mathcal{G}_k = \mathcal{G}_{k-1} \cup \{[F_\ell, V] : \ell \in S,\ V \in \mathcal{G}_{k-1}\}$. The Hörmander-type (strong) bracket condition holds if, at every $\mathbf{x} \in K^\circ$, there is some $k \ge 0$ such that the vectors $V(\mathbf{x})$, $V \in \mathcal{G}_k$, span $\mathbb{R}^3$. The system is strongly stochastically persistent if $(\mathbf{X}, \xi)$ has a unique invariant probability measure $\pi^*$ on $(0, \infty)^3 \times S$ and $\lim_{t\to\infty} \|P(t, \mathbf{x}, k, \cdot) - \pi^*\|_{\mathrm{TV}} = 0$ for every $\mathbf{x} \in (0, \infty)^3$ and $k \in S$. Here $P(t, \mathbf{x}, k, \cdot)$ is the law of $(\mathbf{X}(t), \xi(t))$ started at $(\mathbf{x}, k)$, and $\|\cdot\|_{\mathrm{TV}}$ is the total variation norm.

**Theorem.** Assume (i)–(iv) and consider the invasion rates $\lambda_2(\mu_{13})$ and $\lambda_1(\mu_{23})$. If both are positive, the three species persist stochastically: for every $\varepsilon > 0$ there is $\delta > 0$ with $\liminf_{t\to\infty}\mathbb{P}_{\mathbf{x}}\{X_i(t) \ge \delta,\ i = 1,2,3\} \ge 1 - \varepsilon$; under a Hörmander-type bracket condition the system is strongly stochastically persistent.

## Proof sketch

The invasion rate is the long-run per-capita growth rate of a rare species when the resident community is at its stationary regime. By Itô-type ergodic averaging of $\frac{d}{dt}\log X_i = f_i$, a species that is rare grows like $e^{\lambda t}$. Positivity of both invasion rates gives a Lyapunov function $V = \prod_i x_i^{-p_i}$ (suitably weighted) whose expectation contracts near the boundary, and this yields persistence.

## Sources

- Alexandru Hening, Dang H. Nguyen, Nhu Nguyen and Harrison Watts, "Random Switching in an Ecosystem with Two Prey and One Predator", *SIAM Journal on Mathematical Analysis* 55 (2023), 347–366, <https://doi.org/10.1137/21m1459836>. Preprint version: arXiv:2111.12750 (2021), Theorem 3, <https://doi.org/10.48550/arXiv.2111.12750>.
