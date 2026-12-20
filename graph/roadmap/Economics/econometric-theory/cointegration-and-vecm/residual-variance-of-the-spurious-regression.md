# Residual variance of the regression of one independent random walk on another

Let $y_t = y_{t-1} + v_t$ and $x_t = x_{t-1} + w_t$ ($t \ge 1$) be the two independent random walks of [Limits of sample moments of two independent random walks](sample-moments-of-independent-random-walks.md): the innovations $\xi_t = (v_t, w_t)^\top$ satisfy [Phillips's Assumption 1](phillips-weak-dependence-conditions.md), the sequences $(v_t)$ and $(w_t)$ are independent, $\sigma_v^2, \sigma_w^2 > 0$ are the diagonal entries of the long-run covariance matrix, and each initial value $y_0$, $x_0$ is a constant or a random variable whose distribution does not depend on $T$.

For $T \ge 1$, let $(\hat\alpha, \hat\beta)$ be the [ordinary least-squares estimate](../../../Probability/linear-models-multivariate/ordinary-least-squares/sampling-properties-of-the-ordinary-least-square/ols-estimator.md) in the regression of $y_t$ on a constant and $x_t$,

$$
y_t = \hat\alpha + \hat\beta x_t + \hat u_t, \qquad t = 1, \dots, T,
$$

so that $\hat\beta = \sum_{t=1}^{T} y_t (x_t - \bar x) / \sum_{t=1}^{T} (x_t - \bar x)^2$ and $\hat\alpha = \bar y - \hat\beta \bar x$ when $\sum_{t=1}^{T} (x_t - \bar x)^2 > 0$, and $\hat\alpha = \hat\beta = 0$ otherwise (the linked page's convention), where $\bar x$ and $\bar y$ are the sample means. Let $\hat u_t = y_t - \hat\alpha - \hat\beta x_t$ be the residuals and $s^2 = T^{-1} \sum_{t=1}^{T} \hat u_t^2$ the residual variance, with divisor $T$ as in the source.

Let $V$ and $W$ be independent standard Brownian motions on $[0, 1]$ (the coordinates of a two-dimensional [standard Brownian motion](../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md) started at $0$), and let

$$
\zeta = \frac{\int_0^1 V(r) W(r)\, dr - \int_0^1 V(r)\, dr \int_0^1 W(r)\, dr}{\int_0^1 W(r)^2\, dr - \bigl(\int_0^1 W(r)\, dr\bigr)^2}.
$$

**Theorem (Phillips 1986, equation (A.9)).** As $T \to \infty$,

$$
T^{-1} s^2 \Rightarrow \sigma_v^2 \Bigl[\int_0^1 V(r)^2\, dr - \Bigl(\int_0^1 V(r)\, dr\Bigr)^2 - \zeta^2 \Bigl\{\int_0^1 W(r)^2\, dr - \Bigl(\int_0^1 W(r)\, dr\Bigr)^2\Bigr\}\Bigr],
$$

where $\Rightarrow$ denotes convergence in distribution.

## Remarks

The source's claims beyond the statement above. The source obtains the limit from the identity $T^{-1} s^2 = T^{-2} \sum_{t=1}^{T} (y_t - \bar y)^2 - \hat\beta^2 \, T^{-2} \sum_{t=1}^{T} (x_t - \bar x)^2$ and Lemma 1 (Appendix A.3, p. 331), and uses the same limit, as equation (A.10), for the limits of the Durbin–Watson statistic and of the residual serial correlations (pp. 333–334).

## Depends on

- [Phillips's weak-dependence conditions on innovations](phillips-weak-dependence-conditions.md)
- [Limits of sample moments of two independent random walks](sample-moments-of-independent-random-walks.md)
- [Ordinary least-squares estimator](../../../Probability/linear-models-multivariate/ordinary-least-squares/sampling-properties-of-the-ordinary-least-square/ols-estimator.md)
- [$d$-dimensional Brownian motion](../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md)

## Proof depends on

- [Limits of sample moments of two independent random walks](sample-moments-of-independent-random-walks.md)
- [Continuous mapping theorem](../../../Probability/convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous.md)
- [Converging together in a pseudo-emetric space](../../../Probability/central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/tendsto-in-distribution-of-eventually-ed.md)

## Sources

- P. C. B. Phillips, "Understanding spurious regressions in econometrics", *Journal of Econometrics* 33:311–340, 1986, [doi:10.1016/0304-4076(86)90001-1](https://doi.org/10.1016/0304-4076(86)90001-1), Appendix A.3 (proof of Theorem 1), the definition of $\zeta$ and equation (A.9), p. 331; author's copy: http://korora.econ.yale.edu/phillips/pubs/art/a044.pdf.
