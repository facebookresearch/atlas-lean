# Disease-free equilibria are pointwise attractive under vaccination feedback

This page concerns an age-structured SIRD epidemic model with vaccination given by a state feedback. It asks where the trajectories end up for any nonnegative, locally Lipschitz feedback.

**Model.** With $n$ age classes, the susceptible, infected, recovered and deceased counts satisfy, for $k = 1,\dots,n$,

$$\dot S_k = -\lambda S_k\sum_{j=1}^n \frac{M_{kj}I_j}{N_j} - p_k\theta_k S_k, \qquad \dot I_k = \lambda S_k\sum_{j=1}^n \frac{M_{kj}I_j}{N_j} - (\gamma_{R_k} + \gamma_{D_k})I_k,$$

$$\dot R_k = \gamma_{R_k}I_k + p_k\theta_k S_k, \qquad \dot D_k = \gamma_{D_k}I_k,$$

where $M_{kj} \in [0, N_j]$ is the contact rate between classes, $\lambda$ the transmission probability, $\gamma_{R_k}, \gamma_{D_k} \in [0, 1]$ recovery and death rates, $N_k$ the (constant) class size, and $\theta_k(t)$ a vaccination rate with efficacy $p_k$. A dot denotes the derivative in time $t \ge 0$. The box of admissible states is $B = \{0 \le S_k \le N_k,\ 0 \le I_k \le N_k,\ 0 \le R_k \le N_k,\ 0 \le D_k \le N_k,\ k = 1,\dots,n\} \subset \mathbb{R}^{4n}$.

Write $x = (S_1, \dots, S_n, I_1, \dots, I_n, R_1, \dots, R_n, D_1, \dots, D_n)$ for the state.

**Theorem.** For $k = 1, \dots, n$ let the vaccination rate be of feedback type, $\theta_k(t) = \Theta_k(x(t))$, where $\Theta_k : B \to \mathbb{R}$ is locally Lipschitz and $\Theta_k(x) \ge 0$ for all $x \in B$. Then the set of disease-free equilibria

$$X^\star = \{x \in B : I_k = 0 \text{ and } \theta_k S_k = 0,\ k = 1, \dots, n\}$$

is pointwise attractive: for every initial condition $x_0 \in B$ there is a unique equilibrium $x^\star \in X^\star$ with $x(t) \to x^\star$ as $t \to \infty$, where $x(t)$ is the solution of the model with $x(0) = x_0$.

## Depends on

No page: the statement is self-contained.

## Sources

- Candy Sonveaux, Christophe Prieur, Gildas Besançon and Joseph J. Winkin, "Observer-based output feedback for an age-structured SIRD model", arXiv:2410.19481 (2024), Section III, Proposition 2 (pointwise attractivity of the disease-free equilibria), <https://doi.org/10.48550/arXiv.2410.19481>. Published version: IEEE Transactions on Automatic Control 71 (2026) 583–589, <https://doi.org/10.1109/tac.2025.3600590>.
