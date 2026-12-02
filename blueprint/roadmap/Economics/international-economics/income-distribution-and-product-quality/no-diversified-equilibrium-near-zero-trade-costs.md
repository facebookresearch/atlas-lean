# No diversified trade equilibrium near zero trade costs when the zero-cost solutions differ

In the setting of the [trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md), let $\lambda = (\lambda_L, \lambda_H)$ range over $(0, 1]^2$, where $\lambda_q = 1$ corresponds to $t_q = 0$. For each country $k$ let $\tilde n^k(\lambda) = (\tilde n^k_L(\lambda), \tilde n^k_H(\lambda))$ be the positive solution of the country-$k$ equations with break-even sales $x_q/(1 + \lambda_q)$. It is unique by the [unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md), applied with $f_q/(1 + \lambda_q)$ in place of $f_q$.

**Theorem.**

1. *(Derived.)* Suppose $\tilde n^R_q(1, 1) \ne \tilde n^P_q(1, 1)$ for some quality $q$. Then there is $\delta > 0$ such that for every $\lambda \in (1 - \delta, 1)^2$ (that is, all positive trade costs small enough) no trade equilibrium with incomplete specialization exists.
2. If $N^R = N^P$ and $G^R = G^P$, then $\tilde n^R(\lambda) = \tilde n^P(\lambda)$ for every $\lambda$.

**Proof.** *Continuity step: each map $\lambda \mapsto \tilde n^k(\lambda)$ is continuous on $(0, 1]^2$.* By the proof of the autarky page, $\tilde n^k_L = tN^k/z_L$ and $\tilde n^k_H = (1 - t)N^k/z_H$ with $z_q = x_q/(1 + \lambda_q)$, where $t = t^k(\lambda)$ is the unique zero in $(0, 1)$ of $h(t; \lambda) = \mathbb E^k[r(y; t, \lambda)] - t$ and $r = a\phi_L/(a\phi_L + b\phi_H)$, with $a = (tN^k/z_L)^{\theta_L}$ and $b = ((1 - t)N^k/z_H)^{\theta_H}$. The bounds in the proof of [incomplete specialization when trade costs are high](incomplete-specialization-for-high-trade-costs.md) use only $x_q/2 \le z_q \le x_q$, so they hold for every $\lambda \in (0, 1]^2$. They give $\sigma \in (0, 1/2]$, independent of $\lambda$, with $t^k(\lambda) \in [\sigma, 1 - \sigma]$. The integrand $r$ is continuous in $(t, \lambda)$ with values in $(0, 1)$, so by dominated convergence $h$ is jointly continuous. Let $\lambda_n \to \lambda^*$ in $(0, 1]^2$. Every subsequence of $t^k(\lambda_n) \in [\sigma, 1 - \sigma]$ has a further subsequence converging to some $t^*$, and $h(t^*; \lambda^*) = \lim h(t^k(\lambda_n); \lambda_n) = 0$, so $t^* = t^k(\lambda^*)$ by uniqueness. Hence $t^k(\lambda_n) \to t^k(\lambda^*)$, and $\tilde n^k$ is continuous.

(1) By the continuity step the ratio $\tilde n^R_q(\lambda)/\tilde n^P_q(\lambda)$ tends to $c^* = \tilde n^R_q(1, 1)/\tilde n^P_q(1, 1) \ne 1$ as $\lambda \to (1, 1)$. Put $\varepsilon = |\ln c^*|/2 > 0$ and choose $\delta \in (0, 1)$ with $|\ln(\tilde n^R_q/\tilde n^P_q)(\lambda)| > \varepsilon$ and $\lambda_q > e^{-\varepsilon}$ for all $\lambda \in (1 - \delta, 1]^2$. For such $\lambda$, $|\ln(\tilde n^R_q/\tilde n^P_q)| > \varepsilon > -\ln\lambda_q$, so the condition $\lambda_q < \tilde n^R_q/\tilde n^P_q < 1/\lambda_q$ of part 2 of the [trade-equilibrium theorem](trade-equilibrium-with-incomplete-specialization.md) fails, and no such equilibrium exists.

(2) The two countries' equations are then identical.

## Depends on

- [Trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md)

## Proof depends on

- [Trade equilibrium with incomplete specialization and two quality levels](trade-equilibrium-with-incomplete-specialization.md)
- [Unique autarky equilibrium with two quality levels](unique-autarky-equilibrium-with-two-qualities.md)
- [Incomplete specialization when trade costs are high](incomplete-specialization-for-high-trade-costs.md)
- [Dominated convergence theorem](../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section IV, the positivity condition after (16) on p. 738 ("rarely satisfied when $\lambda_q$ is close to one"; a diversified equilibrium "fails to exist (generically) when transport costs are low") and fn. 20 (near $\lambda_q = 1$ the condition requires $\tilde n^R_q \approx \tilde n^P_q$, "which happens only under exceptional circumstances"; equal sizes and distributions give $\tilde n^R_q = \tilde n^P_q$). Part 1 is derived: it replaces "generically" and "exceptional circumstances" by the explicit hypothesis $\tilde n^R_q(1, 1) \ne \tilde n^P_q(1, 1)$, and $\delta$ is shown to exist but is not computed. The continuity step in the proof is this page's argument. Read in the published version.
