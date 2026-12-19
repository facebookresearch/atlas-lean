# The Marcus–Hush–Chidsey rate saturates at large overpotential

In the uniform-density-of-states Marcus–Hush–Chidsey model, the oxidation rate tends to a finite positive limit as the overpotential grows, a constant reaction-limited rate: unlike the Marcus rate, it shows no inverted region at a metal electrode.

For the [Marcus–Hush–Chidsey oxidation rate](marcus-hush-chidsey-rate.md) with $A,\lambda,k_BT>0$, the limit
$\lim_{\eta\to+\infty}k_{\mathrm{ox}}(\eta)$ exists and is finite and positive. By reciprocity the reduction rate
$k_{\mathrm{red}}(\eta)=k_{\mathrm{ox}}(-\eta)$ tends to the same limit as $\eta\to-\infty$.

## Context

Research-level electrode kinetics. A Tafel plot approaching a reaction-limited current, rather than the unbounded Butler–Volmer exponential or the Marcus maximum, is what Chidsey observed for redox-active monolayers and what this model explains.

## Depends on

- [Marcus–Hush–Chidsey rate at a metal electrode](marcus-hush-chidsey-rate.md)

## Proof depends on

- [Dominated convergence theorem for nonnegative functions](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Gaussian integral as a lower Lebesgue integral](../../../Probability/linear-models-multivariate/student-s-t-and-snedecor-s-f-distributions/lintegral-exp-neg-mul-sq.md)
- [Detailed balance and reciprocity of Marcus–Hush–Chidsey rates](marcus-hush-chidsey-detailed-balance.md)

## Expansion

Substituting $y=x+e\eta$ gives $k_{\mathrm{ox}}(\eta)=A\int G(y)\,\varphi(y-e\eta)\,dy$ with $G(y)=e^{-(y-\lambda)^2/(4\lambda k_BT)}$ and $\varphi(u)=1/(1+e^{u/k_BT})$ strictly decreasing from $1$ to $0$. The integrands are nonnegative, so the integrals are lower Lebesgue integrals; they are dominated by $G$, whose integral is $\sqrt{4\pi\lambda k_BT}$ by the Gaussian integral with $b=1/(4\lambda k_BT)$. Dominated convergence gives the limit, $\lim_{\eta\to+\infty}k_{\mathrm{ox}}(\eta)=A\sqrt{4\pi\lambda k_BT}$, which is finite and positive. Zeng et al. state the saturation in Sec. II ("approaches a constant reaction-limited current"); in their dimensionless form ($x$, $\lambda$ in units of $k_BT$, $\eta$ in units of $k_BT/e$) this value is $k_{\mathrm{ox}}/(Ak_BT)\to2\sqrt{\pi\lambda}$, also the limit of their approximations Eqs. (7) and (9), which are not used here. The same argument gives auxiliary facts that the sources do not state: $k_{\mathrm{ox}}$ is continuous, $k_{\mathrm{ox}}(\eta)\to0$ as $\eta\to-\infty$, and since for $\eta_1<\eta_2$ both $k_{\mathrm{ox}}(\eta_2)-k_{\mathrm{ox}}(\eta_1)$ and $A\sqrt{4\pi\lambda k_BT}-k_{\mathrm{ox}}(\eta)$ are integrals of positive continuous functions, $k_{\mathrm{ox}}$ is strictly increasing with $0<k_{\mathrm{ox}}<A\sqrt{4\pi\lambda k_BT}$.

## Sources

- Y. Zeng, R. Smith, P. Bai and M. Z. Bazant, Simple formula for Marcus–Hush–Chidsey kinetics, *Journal of Electroanalytical Chemistry* 735 (2014), 77–83; numbers from arXiv:1407.5370v1, Sec. II (discussion of Figs. 1–2: no inverted region, constant reaction-limited current), Eqs. (4)–(6), and Sec. III, Eqs. (7) and (9). [arXiv:1407.5370v1](https://arxiv.org/abs/1407.5370v1); [doi:10.1016/j.jelechem.2014.09.038](https://doi.org/10.1016/j.jelechem.2014.09.038)
