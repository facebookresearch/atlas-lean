# Competitive exclusion persists under linear environmental white noise

Under the hypotheses below, including a resource-null direction with nonzero corrected drift, the minimum population decays exponentially almost surely from each positive initial state.

**Model.** Let $m \ge 1$ resources and $n > m$ species be given, with real death rates $\alpha_i$. On a probability space with a filtration, let $B_1, \dots, B_n$ be independent standard real Brownian motions, adapted to the filtration, whose vector increments $B(t) - B(s)$, $s \le t$, are independent of the past at time $s$. Let $\Gamma^{\top}\Gamma = \Sigma = (\sigma_{ij})$, and let $E = \Gamma^{\top} B$ be the [environment](environment.md). The resources are $R_j = \bar R_j - F_j$, where each $F_j$:
- is nonnegative on [nonnegative populations](nonnegative-population.md);
- satisfies $F_j(0) = 0$;
- is unbounded above on nonnegative populations.

The resources are exhausted, $R_j(x) \to -\infty$ as $\|x\| \to \infty$ [within nonnegative populations](population-at-infinity.md), and comparable: for some reals $r_{\min} > 0$ and $r_{\max}$, every resource $j$ satisfies $r_{\min} \le \liminf |R_j(x)|/|R_1(x)| \le r_{\max}$ along the same limit, an extended-real $\liminf$. Let $b_{ij} \ge 0$ with $\sum_j b_{ij} > 0$ for every species $i$.

A [solution](is-linear-noise-solution.md) from $x_0 \in (0, \infty)^n$ of the competition equations with linear noise,

$$dx_i(t) = x_i(t)\Big(-\alpha_i + \sum_{j=1}^m b_{ij} R_j(x(t))\Big)dt + x_i(t)\, dE_i(t), \qquad i = 1, \dots, n,$$

is taken in logarithmic integral form. It is an adapted process $X$ that, almost surely, has the following properties:
- its paths are continuous;
- $X(0) = x_0$ and $X_i(t) > 0$ for all $t \ge 0$;
- its drift is locally integrable;
- it satisfies

$$\ln X_i(t) = \ln x_{0,i} + \int_0^t \Big(-\alpha_i + \sum_j b_{ij} R_j(X(s)) - \frac{\sigma_{ii}}{2}\Big) ds + E_i(t) - E_i(0).$$

**Theorem.** Let $c \ne 0$ satisfy $\sum_{i=1}^n c_i b_{ij} = 0$ for $j = 1, \dots, m$, and suppose that the [corrected drift](corrected-drift.md) of $c$ does not vanish:

$$K = \Big|\sum_{i=1}^n c_i \Big(\alpha_i + \frac{\sigma_{ii}}{2}\Big)\Big| > 0.$$

Replace $c$ by $-c$ if needed so that its corrected drift is $K$ (the [oriented direction](oriented-direction.md)), and let $S$ be the sum of its positive coordinates (its [positive mass](positive-mass.md)). Then $S > 0$.

For each $x_0 \in (0, \infty)^n$, let $X(x_0)$ be a solution from $x_0$. Then for every $x_0 \in (0, \infty)^n$, almost surely

$$\limsup_{t \to \infty} \frac{\ln \min_i X_i(t)}{t} \le -\frac{K}{S} < 0,$$

an extended-real $\limsup$ that may equal $-\infty$, where $\min_i$ is the [minimum density](minimum-density.md). The rate $K/S$ does not depend on $x_0$. In the terms of the source's Definition 3.1, at least one species goes extinct: there is $\alpha > 0$ such that from every $x_0 \in (0, \infty)^n$, almost surely, the $\limsup$ is at most $-\alpha$. No fixed extinct species is selected. The statement concerns these solutions and asserts neither their existence nor their uniqueness.

## Remarks

The source's claims beyond the statement above.

- Hening and Nguyen's Theorem 4.1: if $n$ species compete as in (4.3), there are more species than resources ($n > m$), the resources are functions of the species densities given by (2.2) in such a way that they are eventually used up, and the random temporal variation of the environment is linear, that is $g_i(x) = 1$ for every $x \in [0,\infty)^n$ and every $i = 1, \dots, n$, then from every initial vector of species densities $x(0) \in (0,\infty)^n$, almost surely, some species goes extinct (Theorem 4.1).
- Linear noise can still change which species wins (the source's Example 4.1). For two species on one resource $R = \bar R - a_1x_1 - a_2x_2$ with $a_j, b_i > 0$, $\mu_i = -\alpha_i + b_i \bar R$, $\beta_{ij} = b_i a_j$ and $\Sigma = \operatorname{diag}(\sigma_1^2, \sigma_2^2)$, $\mu_i > \sigma_i^2/2$, species 1 wins and species 2 goes extinct almost surely when $\frac{\mu_1}{b_1}\big(1 - \frac{\sigma_1^2}{2\mu_1}\big) > \frac{\mu_2}{b_2}\big(1 - \frac{\sigma_2^2}{2\mu_2}\big)$, and the reverse holds when the inequality is reversed; noise can thus overturn the deterministic winner $\mu_1/b_1 > \mu_2/b_2$.

## Sources

- A. Hening and D. H. Nguyen, The competitive exclusion principle in stochastic environments, *J. Math. Biol.* 80 (2020), 1323–1351, <https://doi.org/10.1007/s00285-019-01464-y>; preprint arXiv:1810.00954v2 (the version read). Locators follow it: Section 2 (equation (2.1)), Definition 3.1, equation (4.3), Theorem 4.1, Example 4.1, Appendix A (Theorem A.1 and the proof of Theorem 4.1). Theorem A.1 states negativity of the upper limit. The explicit bound $-K/S$ is proved here.
