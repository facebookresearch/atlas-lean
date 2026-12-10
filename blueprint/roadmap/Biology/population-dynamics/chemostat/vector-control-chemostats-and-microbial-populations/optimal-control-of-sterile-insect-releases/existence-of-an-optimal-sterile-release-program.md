# Existence of an optimal sterile release program

This page concerns the minimal-time design of a sterile-male release program for the sex-structured insect model: a free-terminal-time optimal control problem that weighs reaching a small female density, the campaign length and the release effort, and asks whether it has an optimal solution.

**Model.** Let $M$ and $F$ be wild males and fertilized wild females, and $M_S$ released sterile males, released at rate $u(t) \ge 0$:

$$
\begin{aligned}
\dot M &= r\rho\,\frac{F M}{M + \gamma M_S}\,e^{-\beta(M + F)} - \mu_M M,\\
\dot F &= (1 - r)\rho\,\frac{F M}{M + \gamma M_S}\,e^{-\beta(M + F)} - \mu_F F,\\
\dot M_S &= u(t) - \mu_S M_S ,
\end{aligned}
$$

with sex ratio $r \in (0,1)$, fecundity $\rho$, mating competitiveness $\gamma > 0$ of sterile males (a female mates with a wild male with probability $M/(M + \gamma M_S)$), density-dependent larval survival $e^{-\beta(M+F)}$ and mortalities $\mu_M, \mu_F, \mu_S$. The **basic offspring numbers** are

$$
\mathcal{N}_F = \frac{(1 - r)\rho}{\mu_F}, \qquad \mathcal{N}_M = \frac{r\rho}{\mu_M},
$$

and the wild population is naturally persistent when they exceed $1$.

**Controls.** The state starts from fixed values $M(0) > 0$, $F(0) > 0$, $M_S(0) \ge 0$. An admissible pair $(u, T)$ is a terminal time $0 < T < \infty$ together with a measurable release rate $u$ on $[0, T]$ with values in $[0, u_{\max}]$, where $u_{\max} > 0$ is the maximal release capacity. Solutions with bounded measurable $u \in [0, u_{\max}]$ exist, are unique, non-negative and remain in a bounded box. For a control $u$, $F(t)$ denotes the female component of the corresponding solution.

**Critical release rate.** Assume $\mathcal{N}_F > 1$, and let $\phi^{\mathrm{crit}} > 0$ be the unique positive solution of

$$
1 + \phi\Big(1 + \sqrt{1 + \tfrac{2}{\phi}}\Big) = \mathcal{N}_F \exp\Big[-\frac{2}{1 + \sqrt{1 + 2/\phi}}\Big], \qquad \Lambda^{\mathrm{crit}} = \frac{2\mu_S}{\beta\gamma}\,\frac{\phi^{\mathrm{crit}}}{1 + \mathcal{N}_F/\mathcal{N}_M} .
$$

**Cost.** For weights $A_1, \dots, A_4 \ge 0$ and a small target $\varepsilon > 0$, the cost of an admissible pair is

$$
\mathcal{J}(u, T) = A_1\big(F(T) - \varepsilon\big)^2 + \int_0^T \Big(A_2 F(t) + A_3 + \tfrac12 A_4 u(t)^2\Big)\,\mathrm{d}t .
$$

**Theorem.** Assume $\mathcal{N}_F > 1$ and $u_{\max} > \Lambda^{\mathrm{crit}}$. Let $A_1, A_2, A_4 \ge 0$, $A_3 > 0$ and $\varepsilon > 0$, and assume that some admissible pair $(\bar u, \bar T)$ satisfies $\mathcal{J}(\bar u, \bar T) < A_1\big(F(0) - \varepsilon\big)^2$. Then the free-terminal-time problem

$$
\min_{0 \le u(t) \le u_{\max},\ 0 < T < \infty} \mathcal{J}(u, T) = A_1\big(F(T) - \varepsilon\big)^2 + \int_0^T \Big(A_2 F(t) + A_3 + \tfrac12 A_4 u(t)^2\Big)\,\mathrm{d}t
$$

subject to the model has a solution $(u^*, T^*)$: an admissible pair with $\mathcal{J}(u^*, T^*) \le \mathcal{J}(u, T)$ for every admissible pair $(u, T)$.

## Expansion

The two extra hypotheses keep minimizing sequences of terminal times inside a compact subinterval of $(0, \infty)$. Since $\mathcal{J}(u, T) \ge A_3 T$, the condition $A_3 > 0$ bounds $T$ from above. Because the state and the integrand are bounded, $\mathcal{J}(u, T) \to A_1(F(0) - \varepsilon)^2$ as $T \to 0^+$ uniformly in $u$, so the pair $(\bar u, \bar T)$ bounds $T$ away from $0$. That hypothesis forces $A_1 > 0$ and $F(0) \ne \varepsilon$; without it, for instance with $A_1 = 0$, the infimum is approached only as $T \to 0^+$ and is not attained. On a compact range of terminal times, existence follows from Filippov-Cesari type arguments: the state stays bounded, the control set is compact and convex, the dynamics are affine in $u$ and the running cost is convex in $u$. Since $u_{\max} > \Lambda^{\mathrm{crit}}$, the constant control $u_{\max}$ drives $F$ below $\varepsilon$ in finite time, so admissible pairs with finite cost exist.

## Sources

- Pierre-Alexandre Bliman, Daiver Cardona-Salgado, Yves Dumont and Olga Vasilieva, "Optimal Control Approach for Implementation of Sterile Insect Techniques", arXiv (2019), Section 3, Theorem 3, <https://doi.org/10.48550/arXiv.1911.00034>.
- P.-A. Bliman, D. Cardona-Salgado, Y. Dumont and O. Vasilieva, "Implementation of control strategies for sterile insect techniques", Mathematical Biosciences 314 (2019), 43–60, <https://doi.org/10.1016/j.mbs.2019.06.002>.
