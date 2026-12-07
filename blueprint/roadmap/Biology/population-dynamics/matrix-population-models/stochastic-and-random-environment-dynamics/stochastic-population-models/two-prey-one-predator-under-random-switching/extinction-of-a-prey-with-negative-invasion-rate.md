# Extinction of a prey with negative invasion rate

Two prey species and one predator interact, and predation switches at random between two environments. This page asks what happens to a prey that starts rare near the face where it is absent, when its invasion rate against the stationary community of the other prey and the predator is negative.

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

**Boundary measures and invasion rates.** An invariant probability measure of $(\mathbf{X}, \xi)$ is a probability measure on $[0, \infty)^3 \times S$ such that, if $(\mathbf{X}(0), \xi(0))$ has that law, then $(\mathbf{X}(t), \xi(t))$ has the same law for every $t \ge 0$. Let $\mu_{13}$ be the unique invariant probability measure carried by $\{x_1, x_3 > 0, x_2 = 0\} \times \{1, 2\}$ (prey 2 absent). Let $\mu_{23}$ be the unique one carried by $\{x_2, x_3 > 0, x_1 = 0\} \times \{1, 2\}$ (prey 1 absent). Here $\mu_{13}(dx_1, dx_3, j)$ is the part of $\mu_{13}$ in environment $j$, written in the face coordinates $(x_1, x_3)$, and $\mu_{23}(dx_2, dx_3, j)$ is defined in the same way. The invasion rates of the missing prey are

$$
\lambda_2(\mu_{13}) = \int \sum_j \bigl(r - b_2 x_1 - c_2(j) x_3\bigr)\, \mu_{13}(dx_1, dx_3, j), \qquad
\lambda_1(\mu_{23}) = \int \sum_j \bigl(r - b_1 x_2 - c_1(j) x_3\bigr)\, \mu_{23}(dx_2, dx_3, j).
$$

**Compact sets on the faces.** $K_{13}$ denotes an arbitrary compact subset of the open face $\{x_1, x_3 > 0,\ x_2 = 0\}$, viewed as a set of pairs $(x_1, x_3)$ with $x_1 > 0$ and $x_3 > 0$. $K_{23}$ denotes an arbitrary compact subset of the open face $\{x_2, x_3 > 0,\ x_1 = 0\}$, viewed as a set of pairs $(x_2, x_3)$ with $x_2 > 0$ and $x_3 > 0$. An initial state is $(\mathbf{X}(0), \xi(0)) = (\mathbf{x}, i)$ with $\mathbf{x} = (x_1, x_2, x_3)$, and the initial environment is $i = \xi(0) \in S$.

**Theorem.** Assume (i)–(iv). If $\lambda_2(\mu_{13}) < 0$, then for every compact set $K_{13}$ in the open face $\{x_1, x_3 > 0,\ x_2 = 0\}$ and every $\varepsilon > 0$ there is $\delta > 0$ (depending on $K_{13}$ and $\varepsilon$) such that for all initial states with $(x_1, x_3) \in K_{13}$, $0 < x_2 < \delta$ and any initial environment, with probability at least $1 - \varepsilon$, $X_2(t) \to 0$ with $\frac{1}{t}\log X_2(t) \to \lambda_2(\mu_{13})$; symmetrically for $\lambda_1(\mu_{23}) < 0$, with a compact set $K_{23}$ in the face $\{x_2, x_3 > 0,\ x_1 = 0\}$.

The source's extinction theorem prints the limit as "$\lim_{t\to\infty} \frac{X_2(t)}{t}=\lambda_2(\mu_{13})<0$". Since $X_2$ is bounded, $X_2(t)/t \to 0$, so the printed limit is a typo for the logarithmic rate stated here, which is what its proof and the invasion-rate interpretation give.

## Proof sketch

The invasion rate is the long-run per-capita growth rate of a rare species when the resident community is at its stationary regime. By Itô-type ergodic averaging of $\frac{d}{dt}\log X_i = f_i$, a species that is rare grows like $e^{\lambda t}$. Negativity of one rate therefore gives the extinction statement for that prey.

## Sources

- Alexandru Hening, Dang H. Nguyen, Nhu Nguyen and Harrison Watts, "Random Switching in an Ecosystem with Two Prey and One Predator", *SIAM Journal on Mathematical Analysis* 55 (2023), 347–366, <https://doi.org/10.1137/21m1459836>. Preprint version: arXiv:2111.12750 (2021), Theorem 4, parts (1)–(2), <https://doi.org/10.48550/arXiv.2111.12750>.
