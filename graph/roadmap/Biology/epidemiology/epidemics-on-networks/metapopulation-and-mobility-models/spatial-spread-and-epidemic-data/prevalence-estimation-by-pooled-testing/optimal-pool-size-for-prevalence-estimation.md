# Optimal pool size for prevalence estimation

This page is about choosing the pool size when the prevalence of an infection is measured by pooled testing with perfect tests. It asks which pool size makes the precision prefactor of the confidence interval for the prevalence smallest when the number of tests is fixed.

**Perfect tests.** Sample $nN$ individuals at random from a population with unknown prevalence $p \in (0,1)$ and form $n$ pools of size $N$; a pool tests positive when it contains at least one infected individual, which happens with probability $1 - (1-p)^N$. Let $q_\alpha$ be the standard normal quantile of order $1 - \alpha/2$. The width of the asymptotic $(1-\alpha)$ confidence interval for $p$ built from the pooled estimator is asymptotic to $\frac{2q_\alpha}{\sqrt n}$ times the prefactor

$$
g_p(N) = \frac{1-p}{N}\sqrt{\frac{1 - (1-p)^N}{(1-p)^N}},
$$

which depends only on $p$ and $N$. In the minimization below, $p$ is fixed and $N$ is treated as a positive real variable. Here $\log$ is the natural logarithm, and the Lambert $W$ function is the principal branch of the inverse of $w \mapsto w e^w$ on $[-1, \infty)$.

**Proposition.** For fixed number of tests $n$, the prefactor is minimized at

$$
N_{\mathrm{opt}} = -\frac{c_\star}{\log(1-p)}, \qquad c_\star = 2 + W(-2e^{-2}) \approx 1.59,
$$

with $W$ the Lambert $W$ function; equivalently $(1-p)^{N_{\mathrm{opt}}} \approx 0.20$, so about 80% of pools test positive at the optimum (unlike Dorfman's design for case identification).

## Remarks

The source's claims beyond the statement above. For a prevalence of $3\%$, the pool size minimizing the number of tests for perfect tests is $50$, which divides the number of tests needed by $20$ but more than doubles the number of individuals sampled for the same precision (Section I). With false negatives under the source's viral-load model, the optimal pool size stays close to this value (Section IV).

## Sources

- Vincent Brault, Bastien Mallein and Jean-François Rupprecht, "Group testing as a strategy for COVID-19 epidemiological monitoring and community surveillance", *PLOS Computational Biology* 17 (2021), e1008726, <https://doi.org/10.1371/journal.pcbi.1008726>. Preprint version: arXiv:2005.06776 (2020), Section I, the formula for $N_{\mathrm{opt}}$ after Remark 1, <https://doi.org/10.48550/arXiv.2005.06776>.
