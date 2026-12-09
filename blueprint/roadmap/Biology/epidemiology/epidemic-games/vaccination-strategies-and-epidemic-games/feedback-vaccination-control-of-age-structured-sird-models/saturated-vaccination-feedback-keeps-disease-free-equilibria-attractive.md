# Saturated vaccination feedback keeps the disease-free equilibria attractive

This page concerns an age-structured SIRD epidemic model under a vaccination feedback that is bounded by a maximal vaccination rate and switched off once susceptibles or infected are few. It asks whether the epidemic still dies out under this saturated feedback.

**Model.** With $n$ age classes, the susceptible, infected, recovered and deceased counts satisfy, for $k = 1,\dots,n$,

$$\dot S_k = -\lambda S_k\sum_{j=1}^n \frac{M_{kj}I_j}{N_j} - p_k\theta_k S_k, \qquad \dot I_k = \lambda S_k\sum_{j=1}^n \frac{M_{kj}I_j}{N_j} - (\gamma_{R_k} + \gamma_{D_k})I_k,$$

$$\dot R_k = \gamma_{R_k}I_k + p_k\theta_k S_k, \qquad \dot D_k = \gamma_{D_k}I_k,$$

where $M_{kj} \in [0, N_j]$ is the contact rate between classes, $\lambda$ the transmission probability, $\gamma_{R_k}, \gamma_{D_k} \in [0, 1]$ recovery and death rates, $N_k$ the (constant) class size, and $\theta_k(t)$ a vaccination rate with efficacy $p_k$. A dot denotes the derivative in time $t \ge 0$. The box of admissible states is $B = \{0 \le S_k \le N_k,\ 0 \le I_k \le N_k,\ 0 \le R_k \le N_k,\ 0 \le D_k \le N_k,\ k = 1,\dots,n\} \subset \mathbb{R}^{4n}$.

**Saturated feedback.** Let $\theta_k$ be the linearizing state feedback of [the nonnegative linearizing vaccination input](nonnegative-linearizing-vaccination-input.md), let $\theta_{\sup} > 0$ be an amplitude bound, and let $\bar\theta_k = \theta_k$ where $\theta_k \le \theta_{\sup}$ and $\bar\theta_k = \theta_{\sup}$ otherwise. Fix constants $\tilde S_k < \tilde{\tilde S}_k$ and $\tilde I_k < \tilde{\tilde I}_k$. As a function of $x = (S_k, I_1, \dots, I_n) \in [0, N_k]^{n+1}$, let

$$q_k(x) = \begin{cases} 1 & \text{if } S_k \ge \tilde{\tilde S}_k \text{ and } I_k \ge \tilde{\tilde I}_k, \\ \frac{4}{\pi}\arctan\Big(\frac{I_k - \tilde I_k}{\tilde{\tilde I}_k - \tilde I_k}\Big) & \text{if } I_k \le \frac{\tilde{\tilde I}_k - \tilde I_k}{\tilde{\tilde S}_k - \tilde S_k}(S_k - \tilde S_k) + \tilde I_k \text{ and } I_k < \tilde{\tilde I}_k, \\ \frac{4}{\pi}\arctan\Big(\frac{S_k - \tilde S_k}{\tilde{\tilde S}_k - \tilde S_k}\Big) & \text{otherwise,} \end{cases}$$

and define the saturated feedback by $\theta_{\mathrm{sat}_k}(x) = q_k(x)\,\bar\theta_k(x)$ if $S_k \ge \tilde S_k$ and $I_k \ge \tilde I_k$, and $\theta_{\mathrm{sat}_k}(x) = 0$ otherwise.

**Theorem.** Let the gains of the linearizing feedback satisfy, for all $k$, $\alpha^k_1 > (\gamma_{R_k} + \gamma_{D_k})\big(\Gamma + \sum_j M_{kj}\big)$ and $\alpha^k_2 = \gamma_{R_k} + \gamma_{D_k} + \Gamma + \sum_j M_{kj}$, where $\Gamma = \max_k(\gamma_{R_k} + \gamma_{D_k})$. Then, under the saturated state feedback $\theta_k(t) = \theta_{\mathrm{sat}_k}(x(t))$, the set of disease-free equilibria $\{x \in B : I_k = 0 \text{ and } \theta_k S_k = 0,\ k = 1, \dots, n\}$ is pointwise attractive: every solution starting in $B$ converges to one of its points. Moreover, the susceptible, recovered and deceased populations converge to some constants $S_k^\star$, $R_k^\star$ and $D_k^\star$, for $k = 1, \dots, n$.

## Depends on

- [Nonnegative linearizing vaccination input](nonnegative-linearizing-vaccination-input.md)

## Sources

- Candy Sonveaux, Christophe Prieur, Gildas Besançon and Joseph J. Winkin, "Observer-based output feedback for an age-structured SIRD model", arXiv:2410.19481 (2024), Section IV-B, equations (17)–(19) (the saturated feedback) and Proposition 4, <https://doi.org/10.48550/arXiv.2410.19481>. Published version: IEEE Transactions on Automatic Control 71 (2026) 583–589, <https://doi.org/10.1109/tac.2025.3600590>.
