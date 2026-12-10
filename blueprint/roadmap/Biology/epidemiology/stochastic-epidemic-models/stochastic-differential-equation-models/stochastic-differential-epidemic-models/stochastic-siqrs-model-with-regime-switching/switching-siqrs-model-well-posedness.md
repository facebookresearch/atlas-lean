# Switching SIQRS model: well-posedness

This page concerns the stochastic SIQRS epidemic model with Markov regime switching and a general incidence function. It asks whether the system has a unique global solution from every non-negative initial value, and whether the disease-free states form an invariant set.

**Model.** Susceptible $S$, infected $I$, quarantined $Q$ and recovered $R$ hosts, with recovered hosts losing immunity, live in an environment $r(t)$ given by an irreducible continuous-time Markov chain on $\mathcal M = \{1,\dots,m_0\}$, independent of standard Brownian motions $W_1,\dots,W_4$:

$$\begin{aligned}
dS &= \big[A(r) - F(S,I,r)I - \mu(r)S + \gamma_5(r)R\big]dt + \sigma_1(r)S\,dW_1,\\
dI &= \big[F(S,I,r) - \mu(r) - \gamma_1(r) - \gamma_2(r)\big]I\,dt + \sigma_2(r)I\,dW_2,\\
dQ &= \big[\gamma_2(r)I - (\mu(r) + \gamma_3(r) + \gamma_4(r))Q\big]dt + \sigma_3(r)Q\,dW_3,\\
dR &= \big[\gamma_3(r)Q - (\mu(r) + \gamma_5(r))R\big]dt + \sigma_4(r)R\,dW_4,
\end{aligned}$$

with noise intensities $\sigma_i \ne 0$, $i = 1,\dots,4$. All coefficients are functions of the environment state $k \in \mathcal M$, evaluated at $k = r(t)$. Here $A$ is recruitment, $\mu$ natural death, $\gamma_1$ disease death, $\gamma_2$ quarantine, $\gamma_3$ recovery, $\gamma_4$ death in quarantine, $\gamma_5$ loss of immunity, and $F(S,I,k)$ a per-infective incidence function satisfying: $F(\cdot,\cdot,k)$ is locally Lipschitz on $\mathbb R_+^2$ for each $k$; $F$ is continuous in $i$ at $i = 0$ uniformly in $s$, $\lim_{i\to0}\sup_{s\ge0,\,k\in\mathcal M}|F(s,i,k) - F(s,0,k)| = 0$; $F(s,0,k)$ is non-decreasing in $s$; and $F(s,0,k) \le C_F(s+1)$ for some $C_F > 0$ (bilinear, Holling type II and Beddington–DeAngelis forms satisfy these). Write $\mathbb R^4_+ = \{(s,i,q,r) : s, i, q, r \ge 0\}$. An initial value is a point $(s,i,q,r,k)$ giving $(S(0),I(0),Q(0),R(0),r(0))$. A set of states is invariant when a solution started in it stays in it for all $t \ge 0$.

**Theorem.** From every initial value in $\mathbb R^4_+\times\mathcal M$ there is a unique global solution that stays in $\mathbb R^4_+$; the disease-free boundary $\{I = 0\}$ is invariant.

## Sources

- Alexandru Hening, Dang H. Nguyen, Trang Ta and Sergiu C. Ungureanu, "Long-term behavior of stochastic SIQRS epidemic models", *Journal of Mathematical Biology* 90 (2025), 41, <https://doi.org/10.1007/s00285-025-02204-1>. Preprint version: arXiv:2406.01718 (2024), section "Main results and extinction", Theorem thm:wp, part (i), <https://doi.org/10.48550/arXiv.2406.01718>.
