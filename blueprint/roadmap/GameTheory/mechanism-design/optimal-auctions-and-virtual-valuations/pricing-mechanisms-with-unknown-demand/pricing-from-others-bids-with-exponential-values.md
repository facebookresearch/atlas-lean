# Pricing from others’ bids with exponential values

Let the valuations be independent draws from $F(v \mid \theta) = 1 - e^{-\theta v}$ with an unknown $\theta > 0$ and a gamma prior with density

$$
\beta_0^{\alpha_0}\theta^{\alpha_0 - 1}e^{-\beta_0\theta}/\Gamma(\alpha_0)
$$

, $\alpha_0, \beta_0 > 0$, and let $C(X) = cX$ with $c \ge 0$. Given the others' valuations, the posterior of $\theta$ is gamma with parameters $\alpha = \alpha_0 + n - 1$ and $\beta = \beta_0 + \sum_{j \ne i} v_j$, and

$$\hat F_i(v_i \mid v_{-i}) = 1 - \Big(\frac{\beta}{\beta + v_i}\Big)^{\alpha}.$$

If $\alpha > 1$, the virtual valuation $m_i(v) = (1 - 1/\alpha)v_i - \beta/\alpha$ is strictly increasing in $v_i$, and the [Bayes optimal price](with-constant-marginal-cost-the-bayes-optimal-mechanism-prices-each-buyer-from-the-others-bids.md) to buyer $i$ is

$$p_i(v_{-i}) = \frac{\alpha c + \beta}{\alpha - 1} = \frac{\alpha_0 + n - 1}{\alpha_0 + n - 2}\,c + \frac{\beta_0 + \sum_{j \ne i} v_j}{\alpha_0 + n - 2}.$$

The improper prior $(\alpha_0, \beta_0) = (1, 0)$, with $n \ge 2$ and $\sum_{j \ne i} v_j > 0$, gives $p_i = \frac{n}{n-1}c + \frac{1}{n-1}\sum_{j \ne i} v_j$; pricing against the maximum likelihood estimate $\hat\theta = (n-1)/\sum_{j \ne i} v_j$ gives $p_i = c + \frac{1}{n-1}\sum_{j \ne i} v_j$, marginal cost plus the average of the others' bids. In both cases, if the valuations are the first $n$ terms of an i.i.d. sequence with true parameter $\theta_0$, the prices converge almost surely to $c + 1/\theta_0$, the optimal monopoly price for $F(\cdot \mid \theta_0)$.

## Proof sketch

The posterior follows from multiplying the prior by the likelihood $\theta^{n-1}e^{-\theta\sum_{j \ne i} v_j}$. Integrating $e^{-\theta v_i}$ against the posterior gamma density gives $(\beta/(\beta + v_i))^\alpha$. The density is $\alpha\beta^\alpha/(\beta + v_i)^{\alpha+1}$, so $(1 - \hat F_i)/\hat f_i = (\beta + v_i)/\alpha$, which gives $m_i$. The objective $(p - c)(\beta/(\beta + p))^{\alpha}$ is negative for $p < c$, and for $p > c$ its derivative has the sign of $\beta + \alpha c - (\alpha - 1)p$, so it is maximized at $p = (\alpha c + \beta)/(\alpha - 1)$. The maximum likelihood estimate maximizes $(n-1)\log\theta - \theta\sum_{j \ne i} v_j$, and $(p - c)e^{-\hat\theta p}$ is maximized at $p = c + 1/\hat\theta$. By the strong law, $\frac{1}{n-1}\sum_{j \ne i} v_j \to 1/\theta_0$ almost surely, and $c + 1/\theta_0$ maximizes $(p - c)e^{-\theta_0 p}$.

## Depends on

- [Virtual valuations with correlated values](virtual-valuations-with-correlated-values.md)

## Proof depends on

- [With constant marginal cost the Bayes optimal mechanism prices each buyer from the others’ bids](with-constant-marginal-cost-the-bayes-optimal-mechanism-prices-each-buyer-from-the-others-bids.md)
- [Strong law of large numbers from the ergodic theorem](../../../../Dynamics/ergodic-theory/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md)

## Sources

- Ilya Segal, "Optimal Pricing Mechanisms with Unknown Demand", American Economic Review 93(3) (2003), 509–529, doi:10.1257/000282803322156963 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/pricing.pdf), Section III.C, the parametric example (pp. 519–520).
