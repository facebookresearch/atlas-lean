# Competitive exclusion persists under linear environmental white noise

When more species than resources compete and the environmental noise is linear, at least one species goes extinct at an exponential rate, as in the deterministic competitive exclusion principle.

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

**Theorem** (Hening and Nguyen's Theorem 4.1, with the rate its proof in Appendix A gives). Let $c \ne 0$ satisfy $\sum_{i=1}^n c_i b_{ij} = 0$ for $j = 1, \dots, m$, and suppose that the [corrected drift](corrected-drift.md) satisfies

$$K = \Big|\sum_{i=1}^n c_i \Big(\alpha_i + \frac{\sigma_{ii}}{2}\Big)\Big| > 0.$$

For each $x_0 \in (0, \infty)^n$, let $X(x_0)$ be a solution from $x_0$. Replace $c$ by $-c$ if needed so that $\sum_i c_i(\alpha_i + \sigma_{ii}/2) = K$ (the [oriented direction](oriented-direction.md)). Let $S$ be the [sum of the positive coordinates](positive-mass.md) of the result. Then $S > 0$ and $K/S > 0$, and for every $x_0 \in (0, \infty)^n$, almost surely

$$\limsup_{t \to \infty} \frac{\ln \min_i X_i(t)}{t} \le -\frac{K}{S},$$

an extended-real $\limsup$ that may equal $-\infty$. Here $\min_i$ is the [minimum density](minimum-density.md). No fixed extinct species is selected. The statement concerns these solutions and asserts neither their existence nor their uniqueness.

## Remarks

The source's claims beyond the statement above.

- Hening and Nguyen's Theorem 4.1 reads: "Suppose $n$ species compete with each other according to (4.3), the number of species is greater than the number of resources $n > m$, the resources depend on the species densities according to (2.2) so that they eventually get exhausted and the random temporal environmental variation is linear, i.e. $g_i(x) = 1$ for all $x \in [0,\infty)^n$ and all $i = 1, \dots, n$. Then for any initial species densities $x(0) \in (0,\infty)^n$ with probability one at least one species will go extinct." (Theorem 4.1.)

## Sources

- A. Hening and D. H. Nguyen, The competitive exclusion principle in stochastic environments, *J. Math. Biol.* 80 (2020), 1323–1351, <https://doi.org/10.1007/s00285-019-01464-y>; preprint arXiv:1810.00954v2 (the version read). Locators follow it: Section 2 (equation (2.1)), Definition 3.1, equation (4.3), Theorem 4.1, Example 4.1, Appendix A (Theorem A.1 and the proof of Theorem 4.1).
