# Exponential decay under linearizing vaccination

This page concerns vaccination by state feedback in an age-structured SIRD epidemic model. The feedback linearizes the dynamics of the infected count of each age class, and the page asks how fast the infected populations then vanish and what becomes of the susceptible, recovered and deceased counts.

**Model.** With $n$ age classes, the susceptible, infected, recovered and deceased counts satisfy, for $k = 1,\dots,n$,

$$\dot S_k = -\lambda S_k\sum_{j=1}^n \frac{M_{kj}I_j}{N_j} - p_k\theta_k S_k, \qquad \dot I_k = \lambda S_k\sum_{j=1}^n \frac{M_{kj}I_j}{N_j} - (\gamma_{R_k} + \gamma_{D_k})I_k,$$

$$\dot R_k = \gamma_{R_k}I_k + p_k\theta_k S_k, \qquad \dot D_k = \gamma_{D_k}I_k,$$

where $M_{kj}$ is the contact rate between classes, $\lambda$ the transmission probability, $\gamma_{R_k}, \gamma_{D_k}$ recovery and death rates, $N_k$ the (constant) class size, and $\theta_k(t) \ge 0$ a vaccination rate with efficacy $p_k$. A dot denotes the derivative in time $t \ge 0$. Write $C_{kj} = M_{kj}/N_j$.

**Normal form.** Let $\mathcal{D} = \{S_k \ne 0,\ \sum_j M_{kj}I_j/N_j \ne 0,\ k = 1,\dots,n\}$. On $\mathcal{D}$ the system with outputs $h_k = I_k$ has full relative degree, and the coordinates $z_{1k} = I_k$, $z_{2k} = \dot I_k$ (without control) transform it into a normal form. Here the drift terms are $f_k = \lambda S_k\sum_j C_{kj}I_j - (\gamma_{R_k} + \gamma_{D_k})I_k$ and $f_{n+k} = -\lambda S_k\sum_j C_{kj}I_j$, so that $z_{2k} = L_f h_k = f_k$. The Lie derivatives entering the law are

$$L_f^2 h_k = \lambda S_k\sum_{j=1}^n C_{kj}f_j - (\gamma_{R_k} + \gamma_{D_k})f_k + \lambda f_{n+k}\sum_{j=1}^n C_{kj}I_j, \qquad L_{g_k}L_f h_k = -p_k\lambda S_k\sum_{j=1}^n C_{kj}I_j,$$

so that $\ddot I_k = L_f^2 h_k + L_{g_k}L_f h_k\,\theta_k$. The new input $v_k$ is defined by $v_k = -\alpha^k_2 z_{2k} - \alpha^k_1 z_{1k}$, with tuning gains $\alpha^k_1, \alpha^k_2$.

**Theorem (exponential decay under the linearizing feedback).** Let $\alpha^k_1, \alpha^k_2 > 0$. The state feedback $\theta_k = \frac{v_k - L_f^2 h_k}{L_{g_k}L_f h_k}$, with $v_k = -\alpha^k_2 z_{2k} - \alpha^k_1 z_{1k}$, yields the linear closed loop $\ddot I_k + \alpha^k_2\dot I_k + \alpha^k_1 I_k = 0$. As long as the state remains in $\mathcal{D}$, $I_k(t) \le C_k\big(I_k(0) + |\dot I_k(0)|\big)e^{-\mu_k t}$ for some $C_k, \mu_k > 0$, and $S_k, R_k, D_k$ converge.

In this bound $\dot I_k(0) = z_{2k}(0)$ is the initial rate of change of $I_k$. The constant $C_k > 0$ is a positive multiplier, and $\mu_k > 0$ is the exponential decay rate. The source prints $C_k I_k(0)e^{-\mu_k t}$, which fails for $n \ge 2$: with $I_k(0) = 0$ and some $M_{kj}I_j(0) > 0$ one has $\dot I_k(0) > 0$, so $I_k(t) > 0$ for small $t > 0$.

## Expansion

The control enters $\dot S_k$, so $I_k$ has relative degree two: $\ddot I_k = L_f^2 h_k + L_{g_k}L_f h_k\,\theta_k$ with $L_{g_k}L_f h_k = -p_k\lambda S_k\sum_j M_{kj}I_j/N_j$, which is invertible exactly on $\mathcal{D}$. Assigning a Hurwitz second-order dynamics to each $I_k$ gives the exponential bound.

## Sources

- Candy Sonveaux, Christophe Prieur, Gildas Besançon and Joseph J. Winkin, "Observer-based output feedback for an age-structured SIRD model", arXiv:2410.19481 (2024), Section 4, Theorem 1 (exponential stability under the linearizing state feedback), <https://doi.org/10.48550/arXiv.2410.19481>. Published version: IEEE Transactions on Automatic Control 71 (2026) 583–589, <https://doi.org/10.1109/tac.2025.3600590>.
