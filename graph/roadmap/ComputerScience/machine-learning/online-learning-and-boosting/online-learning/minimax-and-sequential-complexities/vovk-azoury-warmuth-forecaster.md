# Vovk–Azoury–Warmuth forecaster for online linear regression

The Vovk–Azoury–Warmuth forecaster for online linear regression with square loss has regret against every fixed linear predictor bounded by a ridge penalty plus a logarithmic determinant term.

**Theorem (Vovk, 2001; Azoury–Warmuth, 2001).** Let $d \ge 1$, $\lambda > 0$ and $T \ge 1$. At round $t = 1, \ldots, T$ the learner sees $x_t \in \mathbb{R}^d$, predicts $\hat y_t$, then observes $y_t$ with $|y_t| \le Y$ and suffers $(\hat y_t - y_t)^2$. With $A_t = \lambda I + \sum_{s \le t} x_s x_s^{\mathsf T}$ and $b_t = \sum_{s \le t} y_s x_s$, the forecaster predicts $\hat y_t = x_t^{\mathsf T} A_t^{-1} b_{t-1}$. Then for every $u \in \mathbb{R}^d$,

$$
\sum_{t=1}^T (\hat y_t - y_t)^2 \le \sum_{t=1}^T (u^{\mathsf T}x_t - y_t)^2 + \lambda\|u\|_2^2 + Y^2 \ln\frac{\det A_T}{\lambda^d} .
$$

If moreover $\|x_t\|_2 \le X$ for all $t$, then $\ln(\det A_T/\lambda^d) \le d\ln\bigl(1 + TX^2/(\lambda d)\bigr)$.

## Expansion

Let $L_t(u) = \sum_{s \le t}(u^{\mathsf T}x_s - y_s)^2 + \lambda\|u\|^2$ and $M_t = \min_u L_t(u)$; the claim is $\sum_t (\hat y_t - y_t)^2 \le M_T + Y^2\ln(\det A_T/\lambda^d)$. Write $a_t = x_t^{\mathsf T}A_{t-1}^{-1}b_{t-1}$ (the ridge prediction) and $z_t = x_t^{\mathsf T}A_t^{-1}x_t \in [0, 1)$. The Sherman–Morrison formula gives $M_t - M_{t-1} = (1 - z_t)(y_t - a_t)^2$ and $\hat y_t = (1 - z_t)a_t$. Hence $(\hat y_t - y_t)^2 - (M_t - M_{t-1}) = z_t y_t^2 - z_t(1 - z_t)a_t^2 \le z_t Y^2$. Finally $\sum_t z_t \le \sum_t \ln\frac{1}{1 - z_t} = \ln\frac{\det A_T}{\det A_0}$ by the matrix determinant lemma, and the last bound follows from the AM–GM inequality on the eigenvalues of $A_T$.

Key unstated prerequisites needed before this node is ready for formalization:

- Sherman–Morrison and matrix determinant lemma for rank-one updates.
- The recursive form of ridge regression and its minimal regularized loss.

## Depends on

- [Follow the regularized leader](../../online-convex-optimization-algorithms/follow-the-regularized-leader.md)

## Proof depends on

- [Follow the regularized leader](../../online-convex-optimization-algorithms/follow-the-regularized-leader.md)
- [Online Newton Step for exp-concave losses](../../online-newton-step-for-exp-concave-losses.md)

## Sources

- K. S. Azoury and M. K. Warmuth, "Relative loss bounds for on-line density estimation with the exponential family of distributions", Machine Learning 43(3) (2001), 211–246, [doi:10.1023/A:1010896012157](https://doi.org/10.1023/A:1010896012157) (relative loss bound for the forward linear regression algorithm).
