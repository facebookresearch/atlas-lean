# Phillips spurious-regression limits for independent random walks

Regressing one random walk on another, independent one by ordinary least squares gives a slope estimate with a non-degenerate random limit, a coefficient of determination with a random limit, and a $t$-statistic that must be divided by $\sqrt{T}$ to have a limiting distribution.

Let $y_t = y_{t-1} + v_t$ and $x_t = x_{t-1} + w_t$ ($t \ge 1$) be the two independent random walks of [Limits of sample moments of two independent random walks](sample-moments-of-independent-random-walks.md): the innovations $\xi_t = (v_t, w_t)^\top$ satisfy [Phillips's Assumption 1](phillips-weak-dependence-conditions.md), the sequences $(v_t)$ and $(w_t)$ are independent, $\sigma_v^2, \sigma_w^2 > 0$ are the diagonal entries of the long-run covariance matrix, and each initial value $y_0$, $x_0$ is a constant or a random variable whose distribution does not depend on $T$.

For $T \ge 1$, let $(\hat\alpha, \hat\beta)$ be the [ordinary least-squares estimate](../../../Probability/linear-models-multivariate/ordinary-least-squares/sampling-properties-of-the-ordinary-least-square/ols-estimator.md) in the regression

$$
y_t = \hat\alpha + \hat\beta x_t + \hat u_t, \qquad t = 1, \dots, T,
$$

so that $\hat\beta = \sum_{t=1}^{T} y_t (x_t - \bar x) / \sum_{t=1}^{T} (x_t - \bar x)^2$ and $\hat\alpha = \bar y - \hat\beta \bar x$ when $\sum_{t=1}^{T} (x_t - \bar x)^2 > 0$, and $\hat\alpha = \hat\beta = 0$ otherwise (the linked page's convention), where $\bar x$ and $\bar y$ are the sample means. Let $\hat u_t = y_t - \hat\alpha - \hat\beta x_t$, $s^2 = T^{-1} \sum_{t=1}^{T} \hat u_t^2$ (divisor $T$, as in the source), and $s_{\hat\beta} = s \bigl(\sum_{t=1}^{T} (x_t - \bar x)^2\bigr)^{-1/2}$. The $t$-ratio is $t_{\hat\beta} = \hat\beta / s_{\hat\beta}$ and the coefficient of determination is $R^2 = \sum_{t=1}^{T} (\hat\alpha + \hat\beta x_t - \bar y)^2 / \sum_{t=1}^{T} (y_t - \bar y)^2$; when $\sum_{t=1}^{T} (x_t - \bar x)^2 = 0$ or $s = 0$, set $t_{\hat\beta} = 0$, and when $\sum_{t=1}^{T} (y_t - \bar y)^2 = 0$, set $R^2 = 0$ (this page's conventions; the source does not treat these events).

Let $V$ and $W$ be independent standard Brownian motions on $[0, 1]$ (the coordinates of a two-dimensional [standard Brownian motion](../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md) started at $0$), and let

$$
\mu = \int_0^1 V(r) W(r)\, dr - \int_0^1 V(r)\, dr \int_0^1 W(r)\, dr, \qquad \zeta = \frac{\mu}{\int_0^1 W(r)^2\, dr - \bigl(\int_0^1 W(r)\, dr\bigr)^2},
$$

$$
\nu = \Bigl\{\int_0^1 V(r)^2\, dr - \Bigl(\int_0^1 V(r)\, dr\Bigr)^2\Bigr\} \Bigl\{\int_0^1 W(r)^2\, dr - \Bigl(\int_0^1 W(r)\, dr\Bigr)^2\Bigr\} - \mu^2.
$$

**Theorem (Phillips 1986, Theorem 1 (a), (b), (c), (e)).** As $T \to \infty$, with $\Rightarrow$ denoting convergence in distribution:

- (a) $\hat\beta \Rightarrow (\sigma_v / \sigma_w) \zeta$;
- (b) $T^{-1/2} \hat\alpha \Rightarrow \sigma_v \bigl\{\int_0^1 V(r)\, dr - \zeta \int_0^1 W(r)\, dr\bigr\}$;
- (c) $T^{-1/2} t_{\hat\beta} \Rightarrow \mu / \nu^{1/2}$;
- (e) $R^2 \Rightarrow \zeta^2 \bigl\{\int_0^1 W(r)^2\, dr - \bigl(\int_0^1 W(r)\, dr\bigr)^2\bigr\} \big/ \bigl\{\int_0^1 V(r)^2\, dr - \bigl(\int_0^1 V(r)\, dr\bigr)^2\bigr\}$.

## Remarks

The source's claims beyond the statement above. Theorem 1 also gives the limit of $T^{-1/2}$ times the $t$-ratio of $\hat\alpha$ (part (d)), shows that the Durbin–Watson statistic converges in probability to $0$ and gives the limit of $T$ times it (part (f)), that the residual serial correlation coefficients satisfy $r_s = 1 + O_p(T^{-1})$ with an explicit limit for $T(r_s - 1)$ (part (g)), and that $T^{-1}$ times the Box–Pierce statistic $Q_k$ converges in probability to $k$ (part (h)) (pp. 316–317). From parts (a)–(d) the source concludes that $\hat\alpha$ and $\hat\beta$ do not converge in probability to constants, that the $t$-ratios have no limiting distributions and their distributions diverge, so that the rejection rate of a conventional test of no relationship based on a fixed critical value such as $1.96$ should increase with $T$, and that $t_{\hat\beta} / \sqrt{T}$ is the correctly standardized statistic (p. 318). Section 3 extends the theory to regressions of $y_t$ on a vector $x_t$ when $(y_t, x_t^\top)$ is an integrated process that is not cointegrated (Theorem 2, pp. 319–320).

## Depends on

- [Phillips's weak-dependence conditions on innovations](phillips-weak-dependence-conditions.md)
- [Limits of sample moments of two independent random walks](sample-moments-of-independent-random-walks.md)
- [Ordinary least-squares estimator](../../../Probability/linear-models-multivariate/ordinary-least-squares/sampling-properties-of-the-ordinary-least-square/ols-estimator.md)
- [$d$-dimensional Brownian motion](../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md)

## Proof depends on

- [Limits of sample moments of two independent random walks](sample-moments-of-independent-random-walks.md)
- [Residual variance of the regression of one independent random walk on another](residual-variance-of-the-spurious-regression.md)
- [Continuous mapping theorem](../../../Probability/convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous.md)
- [Converging together in a pseudo-emetric space](../../../Probability/central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/tendsto-in-distribution-of-eventually-ed.md)

## Related topics

- [Superconsistency of the OLS cointegrating regression](engle-granger-two-step-superconsistency.md), for cointegrated series

## Sources

- P. C. B. Phillips, "Understanding spurious regressions in econometrics", *Journal of Econometrics* 33:311–340, 1986, [doi:10.1016/0304-4076(86)90001-1](https://doi.org/10.1016/0304-4076(86)90001-1), Section 2, regressions (1) and (2), Theorem 1 and the discussion after it, pp. 313–319, and Appendix A.3 (proof of Theorem 1), pp. 330–334; author's copy: http://korora.econ.yale.edu/phillips/pubs/art/a044.pdf.
