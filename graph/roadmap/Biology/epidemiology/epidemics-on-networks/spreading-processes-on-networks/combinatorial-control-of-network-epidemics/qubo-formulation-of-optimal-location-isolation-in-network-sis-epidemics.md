# QUBO formulation of optimal location isolation in network SIS epidemics

**Setting.** A population is split into $M$ locations of sizes $n_i$, coupled by a mobility matrix $A = (A_{ij}) \ge 0$. In the discrete-time network SIS model, with recovery probability $\mu$ and infection rate $\lambda$, the number infected in location $i$ evolves as

$$x_i(t+1) = (1-\mu)\,x_i(t) + \frac{\lambda}{n_i}\big(n_i - x_i(t)\big)\,\alpha_i(\mathbf{u},t), \qquad \alpha_i(\mathbf{u},t) = x_i(t) + (1 - u_i)\sum_{j} A_{ij}x_j(t),$$

where the binary control $u_i \in \{0,1\}$ isolates location $i$ (its residents can be infected only within the location). Over a window of $T$ steps the cost is

$$f(\mathbf{x},\mathbf{u}) = \sum_{i}\sum_{t=1}^{T} x_i(t) + \gamma\sum_i n_i u_i,$$

balancing infections against the population affected by isolation, $\gamma \ge 0$.

**Proposition (well-posedness).** If $\lambda \le \min_i\big(1 + \sum_j A_{ij}\,n_j/n_i\big)^{-1}$, the box $\prod_i [0,n_i]$ is positively invariant, with or without control. (The source's Proposition 1 prints $\max_i$, which is not enough: $M = 2$, $n_1 = 1$, $n_2 = 100$, $A_{12} = 1$, $A_{21} = 0$, $\lambda = 1$ sends $(0,100)$ to $x_1 = 100 > n_1$.)

**Theorem (two-step horizon).** For $T = 2$ and initial state $\bar{\mathbf{x}} = \mathbf{x}(0)$, the optimal isolation policy is $\mathbf{u}^\ast = \mathbf{1} - \mathbf{z}^\ast$, where $\mathbf{z}^\ast$ solves the quadratic unconstrained binary optimisation (QUBO) problem

$$\mathbf{z}^\ast = \arg\min_{\mathbf{z}\in\{0,1\}^M} \sum_i P_i z_i + \sum_{i}\sum_{j \ne i} Q_{ij}\,z_i z_j,$$

with coefficients determined by $\lambda, \mu, \gamma, A, \mathbf{n}$ and $\bar{\mathbf{x}}$ as follows. Write $a_i = 1 - \bar x_i/n_i$ (initial susceptible fraction), $s_i = \sum_j A_{ij}\bar x_j$ (initial imported infection force) and $c_i = \bar x_i\big(1 - \mu + \lambda a_i\big)$, the value of $x_i(1)$ when location $i$ is isolated; when it is open, $x_i(1) = c_i + \lambda a_i s_i$. Then

$$P_i = \lambda a_i s_i\Big[2 - \mu + \lambda\Big(1 - \frac{2c_i + \lambda a_i s_i}{n_i}\Big)\Big] + \lambda\Big(1 - \frac{c_i + \lambda a_i s_i}{n_i}\Big)\sum_j A_{ij}c_j - \gamma n_i,$$

$$Q_{ij} = \lambda^2 A_{ij}\Big[1 - \frac{\bar x_i}{n_i}\Big(1 - \mu + \lambda\Big(1 - \frac{\bar x_i}{n_i}\Big)\Big) - \frac{\lambda}{n_i}\Big(1 - \frac{\bar x_i}{n_i}\Big)\sum_k A_{ik}\bar x_k\Big]\Big(1 - \frac{\bar x_j}{n_j}\Big)\sum_k A_{jk}\bar x_k ,$$

with $A_{ii} = 0$ (self-interaction is the term $x_i$ of $\alpha_i$). Here $Q_{ij}$ is the source's (9b). The linear coefficient differs from the source's (9a), which prints

$$P_i = \lambda a_i s_i + \lambda^2 a_i^2 s_i^2 + \lambda^2\Big[1 - \frac{\bar x_i}{n_i}\big(1 - \mu + \lambda a_i\big)\Big]a_i s_i + \lambda a_i\big(1 - \mu + \lambda a_i\big)\bar x_i s_i - \gamma n_i + \lambda\Big[1 - \frac{\bar x_i}{n_i}\big(1 - \mu + \lambda a_i\big) - \frac{\lambda}{n_i}a_i s_i\Big]\sum_j A_{ij}\big(1 - \mu + \lambda a_j\big)\bar x_j$$

(written in the notation above). Expanding $x_i(1) + x_i(2)$ with the source's own recursion (its (10)–(11)) and $z_i^2 = z_i$ gives the linear part $(1 - \mu)\lambda a_i s_i$ from $(1-\mu)x_i(1)$, which the printed formula omits, and the terms $-\frac{\lambda^2}{n_i}a_i c_i s_i$ and $-\frac{\lambda^3}{n_i}a_i^2 s_i^2$ from the factor $1 - x_i(1)/n_i$, where the printed formula has $+\lambda a_i c_i s_i$ and $+\lambda^2 a_i^2 s_i^2$; the remaining terms agree. With the corrected $P_i$, the cost $f$ equals the QUBO objective plus a constant for every $\mathbf{z}$. The printed $P_i$ can select a different policy: for $M = 2$, $n_1 = n_2 = 10$, $\bar x_1 = \bar x_2 = 2$, $A_{12} = A_{21} = 1$, $\mu = \lambda = 1/2$ (admissible for the proposition above) and $\gamma = 0.4$, the cost is $f = 14.876$ with both locations isolated, $12.966$ with one isolated and $11.648$ with neither, so keeping both open is optimal; the corrected coefficients ($P_i = -1.91$, $Q_{12} = Q_{21} = 0.296$) select it, while the printed ones ($P_i = -0.126$) select isolating exactly one location.

## Expansion

With $z_i = 1 - u_i$ ("open"), $x_i(1)$ is affine in $z_i$ alone, because the controlled force of infection at time $0$ depends only on the initial state; $x_i(2)$ then involves $z_i$ times $x_j(1)$ and $z_i$ times $x_i(1)$, which makes it quadratic in $\mathbf{z}$, and $z_i^2 = z_i$ for binary variables folds the diagonal terms into $P_i$. Summing over locations, with the linear term $-\gamma n_i z_i$ from the isolation cost $\gamma n_i(1 - z_i)$, gives a QUBO, the native input of quantum annealers and of quantum approximate optimisation, so the epidemic-control problem can be solved on quantum hardware or by classical QUBO solvers. The coupling $Q_{ij}$ is nonzero only when $i$ draws infection from $j$'s neighbourhood ($A_{ij} > 0$), and it captures that opening two connected locations together is worse than the sum of opening each. For $T > 2$ the objective becomes a higher-degree polynomial in $\mathbf{z}$; the paper suggests auxiliary variables or Taylor approximations, and a rolling-horizon (model-predictive) use of the $T = 2$ problem for time-varying interventions. The source's Theorem 2 gives an analogous QUBO for the network SIR model, with coefficients (13a)–(13b); it is not stated here, because those printed coefficients have not been re-derived the way (9a) is above.

## Sources

- Lorenzo Zino, Mattia Boggio, Deborah Volpe, Giacomo Orlandi, Giovanna Turvani, Carlo Novara, "A Quantum-Compliant Formulation for Network Epidemic Control", in 2025 IEEE 64th Conference on Decision and Control (CDC) (2025), 3818–3828, <https://doi.org/10.1109/cdc57313.2025.11312245>. Published version of arXiv:2509.00337, cited next; locators there refer to the arXiv version.
- Lorenzo Zino, Mattia Boggio, Deborah Volpe, Giacomo Orlandi, Giovanna Turvani, Carlo Novara, "A Quantum-Compliant Formulation for Network Epidemic Control", arXiv:2509.00337 (2025), Section 2 (network SIS and SIR models, Remark 1, Proposition 1, control), Section 3 (Problem 1) and Section 4 (Theorems 1 and 2, Remark 3), <https://doi.org/10.48550/arXiv.2509.00337>.
