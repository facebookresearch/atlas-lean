# Steady states of the two-branch river problem

This page concerns the steady states of the Fisher–KPP advection–diffusion model on a river where one upper branch flows into one lower branch. It asks for which flow speeds and which values at the junction such steady states exist, how many there are, and what shape they have.

**Setting.** The upper branch $R_U = (-\infty,0)$ flows into the lower branch $R_L = (0,\infty)$ with constant flow speeds $\beta_U, \beta_L > 0$ and cross-section areas $a_U, a_L > 0$ satisfying conservation of flow $a_L\beta_L = a_U\beta_U$. A steady state is a pair of functions, $\varphi_U$ on $R_U$ and $\varphi_L$ on $R_L$. The number $\alpha$ is their common value at the vertex $0$. We write $\varphi_U(-\infty) = \lim_{x\to-\infty}\varphi_U(x)$ and $\varphi_L(+\infty) = \lim_{x\to+\infty}\varphi_L(x)$.

**Theorem.** For $\alpha \in (0,1)$, consider the steady-state problem $-\varphi_i'' + \beta_i\varphi_i' = \varphi_i - \varphi_i^2$, $0 < \varphi_i < 1$ ($i = L, U$), $\varphi_L(0) = \varphi_U(0) = \alpha$, $a_U\varphi_U'(0) = a_L\varphi_L'(0)$. Its solutions satisfy:

1. if $0 < \beta_U < 2$ there is none;
2. if $\beta_L, \beta_U \ge 2$ there is exactly one for every $\alpha \in (0,1)$;
3. if $\beta_U \ge 2 > \beta_L$ there is $\alpha_0 \in (0,1)$ such that there is exactly one for $\alpha \in [\alpha_0,1)$ and none for $\alpha < \alpha_0$;
4. every such steady state is increasing in $x$ with $\varphi_U(-\infty) = 0$, $\varphi_L(+\infty) = 1$; as $x \to -\infty$ it decays like $e^{\frac12(\beta_U - \sqrt{\beta_U^2-4})x}$ (like $|x|e^{x}$ if $\beta_U = 2$), except the one with $\alpha = \alpha_0$, which decays at the faster rate $e^{\frac12(\beta_U + \sqrt{\beta_U^2-4})x}$.

## Depends on

None.

## Proof depends on

- [Fronts of speed c exist exactly for c at or above the minimal speed](../fisher-kpp-travelling-waves/exists-is-front-iff.md)

## Expansion

Steady states are analyzed in the phase plane of $-\varphi'' + \beta\varphi' = \varphi - \varphi^2$. The linearization at $0$ has characteristic roots $\frac12(\beta \pm \sqrt{\beta^2-4})$, which are real iff $\beta \ge 2$, so a positive profile tending to $0$ upstream exists only for $\beta_U \ge 2$.

## Sources

- Yihong Du, Bendong Lou, Rui Peng and Maolin Zhou, "The Fisher-KPP equation over simple graphs: varied persistence states in river networks", Journal of Mathematical Biology (2020), <https://doi.org/10.1007/s00285-020-01474-1>. arXiv:1809.06961. Theorem 1.1.
