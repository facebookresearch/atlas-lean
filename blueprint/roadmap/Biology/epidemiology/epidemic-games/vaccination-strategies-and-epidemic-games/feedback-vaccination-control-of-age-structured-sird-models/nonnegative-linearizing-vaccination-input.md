# Nonnegative linearizing vaccination input

This page concerns the linearizing vaccination feedback for an age-structured SIRD epidemic model. A vaccination rate must be nonnegative to be meaningful, so the page asks how to choose the feedback gains so that the input stays physically admissible and the state stays in its box of admissible values.

**Model.** With $n$ age classes, the susceptible, infected, recovered and deceased counts satisfy, for $k = 1,\dots,n$,

$$\dot S_k = -\lambda S_k\sum_{j=1}^n \frac{M_{kj}I_j}{N_j} - p_k\theta_k S_k, \qquad \dot I_k = \lambda S_k\sum_{j=1}^n \frac{M_{kj}I_j}{N_j} - (\gamma_{R_k} + \gamma_{D_k})I_k,$$

$$\dot R_k = \gamma_{R_k}I_k + p_k\theta_k S_k, \qquad \dot D_k = \gamma_{D_k}I_k,$$

where $M_{kj}$ is the contact rate between classes, $\lambda$ the transmission probability, $\gamma_{R_k}, \gamma_{D_k}$ recovery and death rates, $N_k$ the (constant) class size, and $\theta_k(t)$ a vaccination rate with efficacy $p_k$. A dot denotes the derivative in time. Write $C_{kj} = M_{kj}/N_j$. The box of admissible states is $B = \{0 \le S_k \le N_k,\ 0 \le I_k \le N_k,\ 0 \le R_k \le N_k,\ 0 \le D_k \le N_k,\ k = 1,\dots,n\}$. A set is forward invariant when every trajectory starting in it stays in it.

**Linearizing feedback.** Let $\mathcal{D} = \{S_k \ne 0,\ \sum_j M_{kj}I_j/N_j \ne 0,\ k = 1,\dots,n\}$. The drift terms are $f_k = \lambda S_k\sum_j C_{kj}I_j - (\gamma_{R_k} + \gamma_{D_k})I_k$ and $f_{n+k} = -\lambda S_k\sum_j C_{kj}I_j$. The normal-form coordinates are $z_{1k} = I_k$ and $z_{2k} = \dot I_k$ (without control), which equals $f_k$. The Lie derivatives are

$$L_f^2 h_k = \lambda S_k\sum_{j=1}^n C_{kj}f_j - (\gamma_{R_k} + \gamma_{D_k})f_k + \lambda f_{n+k}\sum_{j=1}^n C_{kj}I_j, \qquad L_{g_k}L_f h_k = -p_k\lambda S_k\sum_{j=1}^n C_{kj}I_j,$$

for the outputs $h_k = I_k$. The state feedback is

$$\theta_k = \frac{v_k - L_f^2 h_k}{L_{g_k}L_f h_k}, \qquad v_k = -\alpha^k_2 z_{2k} - \alpha^k_1 z_{1k},$$

with tuning gains $\alpha^k_1, \alpha^k_2 > 0$.

**Theorem (nonnegativity of the linearizing input).** Let $\Gamma = \max_k(\gamma_{R_k} + \gamma_{D_k})$. If, as long as the state remains in $\mathcal{D}$ under the feedback above, the gains satisfy, for all $k$, $\alpha^k_1 > (\gamma_{R_k} + \gamma_{D_k})\Big(\Gamma + \sum_j M_{kj}\Big)$ and $\alpha^k_2 = \gamma_{R_k} + \gamma_{D_k} + \Gamma + \sum_j M_{kj}$, then the input is nonnegative and $B$ remains forward invariant.

## Expansion

Nonnegativity of $\theta_k$ follows from choosing $\alpha^k_2$ large enough that the required correction always removes susceptibles rather than adding them.

## Sources

- Candy Sonveaux, Christophe Prieur, Gildas Besançon and Joseph J. Winkin, "Observer-based output feedback for an age-structured SIRD model", arXiv:2410.19481 (2024), Section 4, Theorem 2 (non-negativity of the input), <https://doi.org/10.48550/arXiv.2410.19481>. Published version: IEEE Transactions on Automatic Control 71 (2026) 583–589, <https://doi.org/10.1109/tac.2025.3600590>.
