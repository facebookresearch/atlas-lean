# A participation fee extracts all surplus with exponential values

In the [exponential example](pricing-from-others-bids-with-exponential-values.md) with a proper gamma prior ($\alpha_0, \beta_0 > 0$) and zero cost, let the seller give the good free to every buyer, as the Vickrey–Clarke–Groves mechanism does, and charge buyer $i$ the participation fee $\phi_i(v_j) = \alpha_0 v_j - \beta_0$, which depends on the report of another buyer $j \ne i$. Truthful reporting is a dominant strategy, and every buyer's interim expected surplus is zero: $v_i - \mathbb{E}[\phi_i(v_j) \mid v_i] = 0$ for every $v_i$. So with interim rather than ex post participation constraints the seller extracts all surplus, as in Crémer and McLean (1988); ex post individual rationality fails.

## Proof sketch

Buyer $i$'s report affects neither his allocation nor his fee, so truthful reporting is weakly dominant. Given $v_i$, the posterior of $\theta$ is gamma with parameters $\alpha_0 + 1$ and $\beta_0 + v_i$, and $\mathbb{E}[v_j \mid \theta] = 1/\theta$, so $\mathbb{E}[v_j \mid v_i] = \mathbb{E}[1/\theta \mid v_i]$ $= (\beta_0 + v_i)/\alpha_0$, the mean of $1/\theta$ under a gamma law with shape $\alpha_0 + 1 > 1$. Hence $\mathbb{E}[\phi_i(v_j) \mid v_i] = \beta_0 + v_i - \beta_0 = v_i$.

## Depends on

- [Pricing from others’ bids with exponential values](pricing-from-others-bids-with-exponential-values.md)

## Proof depends on

None.

## Sources

- Ilya Segal, "Optimal Pricing Mechanisms with Unknown Demand", American Economic Review 93(3) (2003), 509–529, doi:10.1257/000282803322156963 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/pricing.pdf), Section VI, footnote 30 (p. 525).
