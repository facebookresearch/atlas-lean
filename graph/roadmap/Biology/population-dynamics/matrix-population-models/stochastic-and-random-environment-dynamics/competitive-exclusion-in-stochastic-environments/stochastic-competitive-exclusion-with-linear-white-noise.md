# Competitive exclusion persists under linear environmental white noise

Let $n$ species with densities $x_i$ compete for $m$ abiotic resources $R_j(x) = \bar R_j - F_j(x)$, where each $F_j \ge 0$ is unbounded with $F_j(0) = 0$, so that the resources eventually get exhausted. Per-capita growth rates are linear in the resources and the environment fluctuates by white noise:

$$dx_i(t) = x_i(t)\Big(-\alpha_i + \sum_{j=1}^m b_{ij} R_j(x(t))\Big)dt + x_i(t) g_i(x(t))\, dE_i(t), \qquad i = 1, \dots, n,$$

where $-\alpha_i \le 0$ is the rate of death in the absence of any resource, $E(t) = \Gamma^T B(t)$ for a standard Brownian motion $B$ in $\mathbb{R}^n$ and $\Gamma^T\Gamma = \Sigma = (\sigma_{ij})$.

**Definition** (the source's Definition 3.1). *At least one species goes extinct* means: there is $\alpha > 0$ such that for every $x(0) \in (0, \infty)^n$, almost surely

$$\limsup_{t \to \infty} \frac{\ln \min_i x_i(t)}{t} \le -\alpha.$$

**Theorem.** Suppose $n > m$, the noise is linear ($g_i \equiv 1$ for all $i$), $b_{ij} \ge 0$ with $\sum_j b_{ij} > 0$ for every $i$, each $R_j$ satisfies $\lim_{\|x\| \to \infty} R_j(x) = -\infty$, and

$$0 < r_m \le \liminf_{\|x\| \to \infty} \frac{|R_j(x)|}{|R_1(x)|} \le r_M < \infty, \qquad j = 1, \dots, m.$$

Let $c = (c_1, \dots, c_n)$ be a nontrivial solution of $\sum_{i=1}^n c_i b_{ij} = 0$ for $j = 1, \dots, m$ (one exists because $n > m$), and assume

$$\sum_{i=1}^n c_i \Big(\alpha_i + \frac{\sigma_{ii}}{2}\Big) \ne 0.$$

Then for every $x(0) \in (0, \infty)^n$, almost surely

$$\limsup_{t \to \infty} \frac{\ln \min_i x_i(t)}{t} < 0.$$

## Remarks

The source's claims beyond the statement above. Hening and Nguyen's Theorem 4.1: if $n$ species compete as in (4.3), there are more species than resources ($n > m$), the resources are functions of the species densities given by (2.2) in such a way that they are eventually used up, and the random temporal variation of the environment is linear, that is $g_i(x) = 1$ for every $x \in [0,\infty)^n$ and every $i = 1, \dots, n$, then from every initial vector of species densities $x(0) \in (0,\infty)^n$, almost surely, some species goes extinct (Theorem 4.1).

## Expansion

(The source's Example 4.1, in our words, not a quote.) Linear noise can still change which species wins. For two species on one resource $R = \bar R - a_1x_1 - a_2x_2$ with $a_j, b_i > 0$, $\mu_i = -\alpha_i + b_i \bar R$, $\beta_{ij} = b_i a_j$ and $\Sigma = \operatorname{diag}(\sigma_1^2, \sigma_2^2)$, $\mu_i > \sigma_i^2/2$, species 1 wins and species 2 goes extinct almost surely when $\frac{\mu_1}{b_1}\big(1 - \frac{\sigma_1^2}{2\mu_1}\big) > \frac{\mu_2}{b_2}\big(1 - \frac{\sigma_2^2}{2\mu_2}\big)$, and the reverse holds when the inequality is reversed; noise can thus overturn the deterministic winner $\mu_1/b_1 > \mu_2/b_2$.

## Sources

- A. Hening and D. H. Nguyen, The competitive exclusion principle in stochastic environments, *J. Math. Biol.* 80 (2020), 1323–1351, <https://doi.org/10.1007/s00285-019-01464-y>; preprint arXiv:1810.00954v2 (the version read). Locators follow it: Section 2 (equation (2.1)), Definition 3.1, equation (4.3), Theorem 4.1, Example 4.1, Appendix A (Theorem A.1 and the proof of Theorem 4.1).
