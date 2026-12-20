# Limits of sample moments of two independent random walks

Let $\xi_t = (v_t, w_t)^\top$ ($t \ge 1$) be a sequence of random vectors in $\mathbb{R}^2$ satisfying [Phillips's Assumption 1](phillips-weak-dependence-conditions.md), with the sequences $(v_t)_{t \ge 1}$ and $(w_t)_{t \ge 1}$ independent of each other. Let $P_T = \sum_{t=1}^{T} v_t$ and $Q_T = \sum_{t=1}^{T} w_t$. The long-run covariance matrix of $(\xi_t)$ is then diagonal, with entries

$$
\sigma_v^2 = \lim_{T \to \infty} T^{-1} \mathbb{E}(P_T^2) > 0, \qquad \sigma_w^2 = \lim_{T \to \infty} T^{-1} \mathbb{E}(Q_T^2) > 0.
$$

Let $y_t = y_{t-1} + v_t$ and $x_t = x_{t-1} + w_t$ for $t \ge 1$, where each initial value $y_0$, $x_0$ is either a constant or a random variable whose distribution does not depend on $T$. For $T \ge 1$ let $\bar x = T^{-1} \sum_{t=1}^{T} x_t$ and $\bar y = T^{-1} \sum_{t=1}^{T} y_t$. Let $V$ and $W$ be independent standard Brownian motions on $[0, 1]$, that is, the coordinates of a two-dimensional [standard Brownian motion](../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md) started at $0$; all integrals below are over $[0, 1]$ in $r$.

**Theorem (Phillips 1986, Lemma 1 (a)–(d)).** As $T \to \infty$, the following convergences in distribution hold:

- (a) $T^{-3/2} \sum_{t=1}^{T} x_t \Rightarrow \sigma_w \int_0^1 W(r)\, dr$ and $T^{-3/2} \sum_{t=1}^{T} y_t \Rightarrow \sigma_v \int_0^1 V(r)\, dr$;
- (b) $T^{-2} \sum_{t=1}^{T} x_t^2 \Rightarrow \sigma_w^2 \int_0^1 W(r)^2\, dr$ and $T^{-2} \sum_{t=1}^{T} y_t^2 \Rightarrow \sigma_v^2 \int_0^1 V(r)^2\, dr$;
- (c) $T^{-2} \sum_{t=1}^{T} (x_t - \bar x)^2 \Rightarrow \sigma_w^2 \bigl[\int_0^1 W(r)^2\, dr - \bigl(\int_0^1 W(r)\, dr\bigr)^2\bigr]$ and $T^{-2} \sum_{t=1}^{T} (y_t - \bar y)^2 \Rightarrow \sigma_v^2 \bigl[\int_0^1 V(r)^2\, dr - \bigl(\int_0^1 V(r)\, dr\bigr)^2\bigr]$;
- (d) $T^{-2} \sum_{t=1}^{T} y_t x_t \Rightarrow \sigma_v \sigma_w \int_0^1 V(r) W(r)\, dr$.

These convergences hold jointly: the vector of the seven statistics in (a)–(d) converges in distribution to the vector of the seven limits, all built from the same pair $(V, W)$. The source states the seven convergences separately; the joint form is derived here from its proof (Appendix A.2), which writes each statistic as a continuous functional of the pair of standardized partial-sum processes plus a term converging to zero in probability. The limits do not depend on the initial values $y_0$, $x_0$.

## Remarks

The source's claims beyond the statement above. Lemma 1 also gives the limits (e) of $T^{-1} \sum_{t=r}^{T} y_t (y_t - y_{t-r})$ and $T^{-1} \sum_{t=r}^{T} x_t (x_t - x_{t-r})$, and (f) of $T^{-1} \sum_{t=r}^{T} y_t (x_t - x_{t-r}) + T^{-1} \sum_{t=r}^{T} x_t (y_t - y_{t-r})$, in terms of $V(1)$, $W(1)$ and the autocovariance limits of the innovations (pp. 314–315); the source uses them for the Durbin–Watson and residual-autocorrelation statistics. The source's proof of (a)–(d) (Appendix A.2, pp. 326–327) controls the remainder terms with a strong law of large numbers for $\alpha$-mixing sequences, which it credits to McLeish, and, for (d), with a stochastic-integral limit that it credits to Phillips and Durlauf. The source also computes that the limit $\sigma_w \int_0^1 W(r)\, dr$ in (a) is normal with mean $0$ and variance $\sigma_w^2 / 3$ (p. 316).

## Depends on

- [Phillips's weak-dependence conditions on innovations](phillips-weak-dependence-conditions.md)
- [$d$-dimensional Brownian motion](../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md)

## Proof depends on

- [Multivariate invariance principle for weakly dependent innovations](multivariate-invariance-principle-for-weakly-dependent-innovations.md)
- [Continuous mapping theorem](../../../Probability/convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous.md)
- [Converging together in a pseudo-emetric space](../../../Probability/central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/tendsto-in-distribution-of-eventually-ed.md)

## Sources

- P. C. B. Phillips, "Understanding spurious regressions in econometrics", *Journal of Econometrics* 33:311–340, 1986, [doi:10.1016/0304-4076(86)90001-1](https://doi.org/10.1016/0304-4076(86)90001-1), Section 2, equation (4) and Lemma 1 (a)–(d), pp. 314–316, and Appendix A.2 (proof of Lemma 1), pp. 326–327; author's copy: http://korora.econ.yale.edu/phillips/pubs/art/a044.pdf.
