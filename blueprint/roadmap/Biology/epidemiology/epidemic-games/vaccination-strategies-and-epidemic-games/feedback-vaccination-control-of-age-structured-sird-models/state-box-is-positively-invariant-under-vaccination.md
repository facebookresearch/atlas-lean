# The state box is positively invariant under nonnegative vaccination

This page concerns an age-structured SIRD epidemic model with vaccination. It asks whether nonnegative vaccination rates keep every count between zero and its class size.

**Model.** With $n$ age classes, the susceptible, infected, recovered and deceased counts satisfy, for $k = 1,\dots,n$,

$$\dot S_k = -\lambda S_k\sum_{j=1}^n \frac{M_{kj}I_j}{N_j} - p_k\theta_k S_k, \qquad \dot I_k = \lambda S_k\sum_{j=1}^n \frac{M_{kj}I_j}{N_j} - (\gamma_{R_k} + \gamma_{D_k})I_k,$$

$$\dot R_k = \gamma_{R_k}I_k + p_k\theta_k S_k, \qquad \dot D_k = \gamma_{D_k}I_k,$$

where $M_{kj} \in [0, N_j]$ is the contact rate between classes, $\lambda$ the transmission probability, $\gamma_{R_k}, \gamma_{D_k} \in [0, 1]$ recovery and death rates, $N_k$ the (constant) class size, and $\theta_k(t)$ a vaccination rate with efficacy $p_k$. A dot denotes the derivative in time $t \ge 0$. The box of admissible states is $B = \{0 \le S_k \le N_k,\ 0 \le I_k \le N_k,\ 0 \le R_k \le N_k,\ 0 \le D_k \le N_k,\ k = 1,\dots,n\} \subset \mathbb{R}^{4n}$.

**Theorem.** For $k = 1, \dots, n$ let $\theta_k \in L^\infty_{\mathrm{loc}}(\mathbb{R}_+)$, a locally essentially bounded function of time, with $\theta_k(t) \ge 0$ for all $t \ge 0$. Then the compact set $B$ is positively invariant for the model: every solution starting in $B$ stays in $B$ for all $t \ge 0$.

## Depends on

No page: the statement is self-contained.

## Sources

- Candy Sonveaux, Christophe Prieur, Gildas Besançon and Joseph J. Winkin, "Observer-based output feedback for an age-structured SIRD model", arXiv:2410.19481 (2024), Section III, Proposition 1 (positive invariance of the state box), <https://doi.org/10.48550/arXiv.2410.19481>. Published version: IEEE Transactions on Automatic Control 71 (2026) 583–589, <https://doi.org/10.1109/tac.2025.3600590>.
