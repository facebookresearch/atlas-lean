# Optimal radiotherapy fractionation with dose bounds: maximizing tumor effect

Under the linear-quadratic model, a [treatment](../../params-7.md) of $N \ge 1$ fractions of doses $d = (d_1, \dots, d_N)$ produces the [tumor effect](../../tumor-effect.md) $E_T(N,d) = \alpha_T \sum_{i=1}^N d_i + \beta_T \sum_{i=1}^N d_i^2$ (summing the [per-fraction tumor effect](../../phi-t.md) $\alpha_T r + \beta_T r^2$) and the [organ-at-risk (OAR) effect](../../oar-effect.md) $E_{OAR}(N,d) = \alpha_0 \delta \sum_{i=1}^N d_i + \beta_0 \delta^2 \sum_{i=1}^N d_i^2$, where $\alpha_T, \beta_T > 0$ and $\alpha_0, \beta_0 > 0$ are the radiosensitivities of tumor and OAR, $\delta > 0$ is the fraction of the dose reaching the OAR, and $0 < d_{\min} < d_{\max}$ are dose bounds (the surviving fraction of cells is $e^{-E}$). The healing problem $(P_1)$ is to maximize $E_T(N,d)$ over $N \ge 1$ and $d \in \mathbb R^N$ subject to [$E_{OAR}(N,d) \le \gamma_{OAR}$](../../feasible.md) and $d_{\min} \le d_i \le d_{\max}$, for a positive budget $\gamma_{OAR}$; [a solution](../../is-optimal-4.md) is feasible with tumor effect at least that of every feasible treatment. Write $\varphi_0(r) = \alpha_0 \delta r + \beta_0 \delta^2 r^2$ ([per-fraction OAR effect](../../phi0.md)),

$$ \lambda_0 = \max\left\{1, \frac{\gamma_{OAR}}{\varphi_0(d_{\max})}\right\}, \qquad \rho_0 = \frac{\gamma_{OAR}}{\varphi_0(d_{\min})}, \qquad \omega_\delta = \frac{\alpha_T}{\beta_T} - \frac{\alpha_0}{\beta_0 \delta}, $$

([number of fractions at maximal dose that fit the budget](../../lambda0.md), [at minimal dose](../../rho0.md), [the hyper- versus hypofractionation discriminant](../../omega.md)), and, for $N$ fractions, [$\bar d_0(N)$](../../equal-dose.md) for the equal dose that exhausts the OAR budget, $N \varphi_0(\bar d_0) = \gamma_{OAR}$:

$$ \bar d_0(N) = \frac{-\alpha_0 N + \sqrt{(\alpha_0 N)^2 + 4 \beta_0 N \gamma_{OAR}}}{2 \beta_0 \delta N}. $$

Assume $\rho_0 \ge 2$ (so $(P_1)$ has a solution and at least two fractions are feasible). The optimal fractionation falls into four cases:

- If $\lfloor\lambda_0\rfloor = \lfloor\rho_0\rfloor$, [the unique solution is $N = \lfloor\lambda_0\rfloor$ fractions, all at $d_{\max}$](../../is-optimal-iff-of-floor-eq.md).
- If $\lfloor\lambda_0\rfloor < \lfloor\rho_0\rfloor$ and $\omega_\delta > 0$, [the unique solution is **hyperfractionation**: $N = \lfloor\rho_0\rfloor$ equal fractions of dose $\bar d_0(\lfloor\rho_0\rfloor)$](../../is-optimal-iff-of-omega-pos.md), using [the identity relating tumor and OAR effect](../../tumor-effect-eq.md) and that [the total dose is bounded by $N \bar d_0(N)$](../../sum-le-mul-equal-dose.md), [attained only by equal doses](../../eq-equal-dose-of-mul-le-sum.md).
- If $\lfloor\lambda_0\rfloor < \lfloor\rho_0\rfloor$ and $\omega_\delta < 0$, [a solution is **hypofractionation**](../../is-optimal-floor-or-hypo-schedule-of-ome.md): either [$N = \lfloor\lambda_0\rfloor$ fractions at $d_{\max}$](../../is-optimal-floor-of-omega-neg.md), or [the $N = \lceil\lambda_0\rceil$-fraction schedule](../../is-optimal-hypo-schedule-of-omega-neg.md) of which [$K$](../../min-dose-count.md) are at $d_{\min}$, at most one is at [an intermediate dose $d^*$](../../intermediate-dose.md) and the rest are at $d_{\max}$ ([the whole schedule](../../hypo-schedule.md), [feasible and exhausting the budget](../../feasible-hypo-schedule.md)), where $K = \lfloor (N\varphi_0(d_{\max}) - \gamma_{OAR}) / (\varphi_0(d_{\max}) - \varphi_0(d_{\min})) \rfloor$ and $d^*$ solves $\varphi_0(d^*) = \gamma_{OAR} - K\varphi_0(d_{\min}) - (N-K-1)\varphi_0(d_{\max})$ ([no intermediate dose when that ratio is an integer](../../intermediate-dose-eq-dmax.md)). Which candidate is optimal [is decided by comparing tumor effects](../../floor-ceil-lambda0-mono.md), since [the hypofractionated schedule beats every treatment with at least as many fractions](../../tumor-effect-le-hypo-schedule.md).
- If $\omega_\delta = 0$, [every feasible pair with $E_{OAR} = \gamma_{OAR}$ is optimal](../../is-optimal-of-omega-eq-zero.md); if moreover $\lfloor\lambda_0\rfloor < \lfloor\rho_0\rfloor$, [a treatment is optimal if and only if it is feasible with $E_{OAR} = \gamma_{OAR}$](../../is-optimal-iff-of-omega-eq-zero.md), in particular [the equal-dose budget-exhausting schedules](../../is-optimal-equal-dose-of-omega-eq-zero.md).

Dependence on the parameters: if $\omega_\delta > 0$, the optimal $N$ is $\lfloor\rho_0\rfloor$, and [$\lfloor\rho_0\rfloor$ does not decrease when $\gamma_{OAR}$ increases or when $\alpha_0$, $\beta_0$, $\delta$ or $d_{\min}$ decrease, and does not involve $\alpha_T$, $\beta_T$ or $d_{\max}$](../../floor-rho0-mono.md); if $\omega_\delta < 0$, the optimal $N$ is $\lfloor\lambda_0\rfloor$ or $\lceil\lambda_0\rceil$, and [these two likewise do not decrease when $\gamma_{OAR}$ increases or when $\alpha_0$, $\beta_0$, $\delta$ or $d_{\max}$ decrease, and do not involve $\alpha_T$, $\beta_T$ or $d_{\min}$](../../floor-ceil-lambda0-mono.md).

## Remarks

**The source's claims beyond the statement above.**

> Unless all the components of the solution are the same, the uniqueness of solution fails: it is enough to take two indices $i, j \in \{1, ..., N\}$ such that $\bar d_i \ne \bar d_j$ and interchange these coordinates to generate a new solution.

— Remark 1 b).

> Let us note that for the majority of tumors $\alpha_T / \beta_T > \alpha_0 / \beta_0$ and therefore, the case $\omega_\delta > 0$ is more frequent in clinical practice.

— Remark 2 b).

> Let us assume $d_{\min} > 0$, $\rho_0 \ge 2$ and $(N, d^N)$ is a solution of $(P_1)$. Then, $N$ is an increasing function of $\gamma_{OAR}$, decreasing with respect to $\alpha_0$, $\beta_0$ and $\delta$ and independent of $\alpha_T$ and $\beta_T$. Moreover, a) when $\omega_\delta > 0$, $N$ is also decreasing with respect to $d_{\min}$ and independent of $d_{\max}$; b) when $\omega_\delta < 0$, $N$ is also decreasing with respect to $d_{\max}$ and independent of $d_{\min}$.

— Corollary 1.

## Sources

- L. A. Fernández and L. Fernández, *Analytical solution to the radiotherapy fractionation problem including dose bound constraints*, arXiv:2102.08237 (2021), Section "Maximizing the effect of radiation on the tumor", Theorems 4–8, Proposition 3, Corollary 1. <https://doi.org/10.48550/arXiv.2102.08237> Published version: Operations Research Forum 3 (2022) 40, <https://doi.org/10.1007/s43069-022-00146-8>.
