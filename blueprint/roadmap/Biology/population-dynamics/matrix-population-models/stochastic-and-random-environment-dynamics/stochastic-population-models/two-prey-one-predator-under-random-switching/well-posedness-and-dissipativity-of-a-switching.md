# Well-posedness and dissipativity of a switching two-prey one-predator system

Two prey species and one predator interact through Lotka–Volterra competition and predation, and the predation coefficients switch at random between two environmental states. This page asks whether the switched system has unique solutions that stay bounded and stay positive.

**Model.** Prey $X_1, X_2$ and predator $X_3$ follow

$$
\dot X_i = X_i f_i(\mathbf{X}, \xi(t)), \qquad
f_1 = r - x_1 - b_1 x_2 - c_1(j) x_3, \quad
f_2 = r - x_2 - b_2 x_1 - c_2(j) x_3, \quad
f_3 = e_1(j) x_1 + e_2(j) x_2 - d,
$$

where $\mathbf{X} = (X_1, X_2, X_3)$ and $f_i = f_i(\mathbf{x}, j)$ is evaluated at $\mathbf{x} = (x_1, x_2, x_3) \in \mathbb{R}_+^3 = [0, \infty)^3$ and environment $j \in S$. Here $\xi(t) \in S = \{1, 2\}$ is an irreducible continuous-time Markov chain (environmental state). Only the predation coefficients $c_i(j) > 0$ and conversion efficiencies $e_i(j) > 0$ depend on the state, and $r, d, b_1, b_2 > 0$. An initial state is a pair $(\mathbf{X}(0), \xi(0)) \in \mathbb{R}_+^3 \times S$. A nonnegative solution is one with $\mathbf{X}(0) \in \mathbb{R}_+^3$. An interior initial condition is one with $\mathbf{X}(0)$ in the open orthant $(0, \infty)^3$, and remaining interior means $\mathbf{X}(t) \in (0, \infty)^3$ for all $t \ge 0$ with probability one.

**Theorem.** For the switching system above, for every initial state there is a unique solution; there is a compact set that every nonnegative solution eventually enters and never leaves, and interior initial conditions remain interior.

## Sources

- Alexandru Hening, Dang H. Nguyen, Nhu Nguyen and Harrison Watts, "Random Switching in an Ecosystem with Two Prey and One Predator", *SIAM Journal on Mathematical Analysis* 55 (2023), 347–366, <https://doi.org/10.1137/21m1459836>. Preprint version: arXiv:2111.12750 (2021), Theorem 1, <https://doi.org/10.48550/arXiv.2111.12750>.
