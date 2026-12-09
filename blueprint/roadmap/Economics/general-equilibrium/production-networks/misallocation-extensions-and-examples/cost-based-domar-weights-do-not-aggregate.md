# Cost-based Domar weights do not aggregate

Consider the [vertical economy with markups](../productivity-and-misallocation/vertical-economy-with-markups.md) with $N \ge 2$ producers and a uniform markup $\mu_k = \mu > 1$. Aggregate all producers into one industry $S$. Its *aggregate intermediate input share* $\Omega_{SS}$ is the industry's purchases from itself as a share of its total sales, and its *aggregated cost-based Domar weight* is $\tilde\lambda_S = (1 - \mu\,\Omega_{SS})^{-1}$, computed from the aggregated data with markup $\mu$.

**Theorem.**

$$\Omega_{SS} = \frac{\mu^{-1} - \mu^{-N}}{1 - \mu^{-N}}, \qquad \tilde\lambda_S = \frac{\mu^N - 1}{\mu - 1} = \sum_{k=0}^{N-1} \mu^k,$$

while a common productivity shock to all producers has $\frac{d\log Y}{d\log A} = \sum_{k=1}^N \tilde\lambda_k = N$. Since $\mu > 1$ and $N \ge 2$, $\tilde\lambda_S \ne N$: aggregated input-output data cannot be used to compute the impact of the aggregated shock.

**Proof.**

- *Sales and purchases.* By the vertical economy with markups, $\lambda_k = \mu^{-(k-1)}$ and $\tilde\lambda_k = 1$. Total sales of $S$, as a share of GDP, are $\sum_{k=1}^N \mu^{-(k-1)}$. Producer $k < N$ buys only from $k + 1$, spending all of producer $k+1$'s sales, so the purchases of $S$ from itself are $\sum_{k=2}^N \mu^{-(k-1)}$. Hence

    $$\Omega_{SS} = \frac{\sum_{k=1}^{N-1} \mu^{-k}}{\sum_{k=0}^{N-1} \mu^{-k}} = \frac{\mu^{-1} - \mu^{-N}}{1 - \mu^{-N}}.$$

- *Aggregated weight.*

    $$1 - \mu\Omega_{SS} = \frac{1 - \mu^{-N} - 1 + \mu^{-(N-1)}}{1 - \mu^{-N}} = \frac{\mu^{-N}(\mu - 1)}{1 - \mu^{-N}},$$

    so $\tilde\lambda_S = \frac{\mu^N - 1}{\mu - 1}$.

- *Comparison.* Output is $Y = A_1 \cdots A_N L$, so a common shock has $d\log Y/d\log A = N$. For $\mu > 1$, $\sum_{k=0}^{N-1}\mu^k > N$ because every term with $k \ge 1$ exceeds $1$. ∎

## Depends on

- [Vertical economy with markups](../productivity-and-misallocation/vertical-economy-with-markups.md)

## Proof depends on

- [Vertical economy with markups](../productivity-and-misallocation/vertical-economy-with-markups.md)

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Appendix J (aggregation of cost-based Domar weights), equations (104)–(106). Locators are to NBER Working Paper 24007, revised October 2020. Page 91.
