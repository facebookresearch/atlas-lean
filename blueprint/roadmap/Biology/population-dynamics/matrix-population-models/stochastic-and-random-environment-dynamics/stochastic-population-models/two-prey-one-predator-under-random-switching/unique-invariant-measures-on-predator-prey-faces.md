# Unique invariant measures on predator-prey faces

In a two-prey one-predator system where predation switches at random between two environments, one prey may be absent. Then the other prey and the predator evolve on a boundary face. This page asks whether the stationary regime of the system on each such face is unique.

**Model.** Prey $X_1, X_2$ and predator $X_3$ follow

$$
\dot X_i = X_i f_i(\mathbf{X}, \xi(t)), \qquad
f_1 = r - x_1 - b_1 x_2 - c_1(j) x_3, \quad
f_2 = r - x_2 - b_2 x_1 - c_2(j) x_3, \quad
f_3 = e_1(j) x_1 + e_2(j) x_2 - d,
$$

where $\mathbf{X} = (X_1, X_2, X_3)$ and $f_i = f_i(\mathbf{x}, j)$ is evaluated at $\mathbf{x} = (x_1, x_2, x_3) \in [0, \infty)^3$ and environment $j \in S$. Here $\xi(t) \in S = \{1, 2\}$ is an irreducible continuous-time Markov chain (environmental state) with stationary law $\pi = (\pi_1, \pi_2)$. Only the predation coefficients $c_i(j) > 0$ and conversion efficiencies $e_i(j) > 0$ depend on the state, and $r, d, b_1, b_2 > 0$. Assume:

- (i) $b_1 < 1$ and $b_2 < 1$;
- (ii) $r\sum_{j\in S} e_i(j)\pi_j > d$ for $i = 1, 2$;
- (iii) $c_1(i)e_1(j) - c_1(j)e_1(i) \ne 0$ for some $i, j \in S$;
- (iv) $c_2(i)e_2(j) - c_2(j)e_2(i) \ne 0$ for some $i, j \in S$.

By (ii) the predator can invade either prey at its carrying capacity $r$.

**Invariant measures on the faces.** An invariant probability measure of $(\mathbf{X}, \xi)$ is a probability measure $\mu$ on $[0, \infty)^3 \times S$ with this property: if $(\mathbf{X}(0), \xi(0))$ has law $\mu$, then $(\mathbf{X}(t), \xi(t))$ has law $\mu$ for every $t \ge 0$. The open face $\{x_1, x_3 > 0, x_2 = 0\}$ is the set of states where prey 2 is absent and prey 1 and the predator are present. The open face $\{x_2, x_3 > 0, x_1 = 0\}$ is the set of states where prey 1 is absent. Write $\mu_{13}$ for an invariant probability measure of $(\mathbf{X}, \xi)$ that puts all its mass on $\{x_1, x_3 > 0, x_2 = 0\} \times \{1, 2\}$. Write $\mu_{23}$ for one that puts all its mass on $\{x_2, x_3 > 0, x_1 = 0\} \times \{1, 2\}$.

**Theorem.** Under assumptions (i)–(iv), there are unique invariant probability measures $\mu_{13}$ on $\{x_1, x_3 > 0, x_2 = 0\} \times \{1, 2\}$ and $\mu_{23}$ on $\{x_2, x_3 > 0, x_1 = 0\} \times \{1, 2\}$.

## Sources

- Alexandru Hening, Dang H. Nguyen, Nhu Nguyen and Harrison Watts, "Random Switching in an Ecosystem with Two Prey and One Predator", *SIAM Journal on Mathematical Analysis* 55 (2023), 347–366, <https://doi.org/10.1137/21m1459836>. Preprint version: arXiv:2111.12750 (2021), Theorem 2, <https://doi.org/10.48550/arXiv.2111.12750>.
