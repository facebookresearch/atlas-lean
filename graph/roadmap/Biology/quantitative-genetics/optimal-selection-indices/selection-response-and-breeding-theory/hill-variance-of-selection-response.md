# Hill's variance of response to selection

In a closed selection line, the realized response varies among replicates: drift of the line mean contributes about $2F_t\sigma_A^2$ and sampling of the two measured generation means about $2\sigma_P^2/M$.

Let a closed line of effective size $N_e\ge1$ follow the infinitesimal model with constant additive variance $\sigma_A^2$ and phenotypic variance $\sigma_P^2$, let $F_t=1-(1-1/(2N_e))^t$, let the realized response be $\hat R_t=\hat{\bar z}_t-\hat{\bar z}_0$, the difference of the means of $M\ge1$ measured individuals in generations $t$ and $0$, and assume measured individuals within a generation are unrelated and environmental deviations are independent across individuals and generations.

**Theorem (Hill, 1977).** Under the hypotheses above, to first order in $1/N_e$ and $1/M$, the variance among replicate lines of the realized response is

$$
\operatorname{Var}(\hat R_t)\approx2F_t\,\sigma_A^2+\frac{2\sigma_P^2}{M},\qquad 2F_t\approx\frac{t}{N_e}\quad(1\le t\ll N_e).
$$

The first term is drift of the line mean and the second the sampling error of the two measured means; exact expressions add covariance terms of order $1/(N_eM)$ from relatedness of measured individuals.

## Depends on

None.

## Proof depends on

- [Neutral drift of the mean of an additive trait under the infinitesimal model](../../mendelian-segregation-and-the-infinitesimal-mode/neutral-drift-of-a-quantitative-trait-mean.md)
- [The infinitesimal model of inheritance](../../mendelian-segregation-and-the-infinitesimal-mode/infinitesimal-model-definition.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Drift variance of the mean breeding value under the infinitesimal model.
2. Sampling error of observed generation means.
3. Combined variance of cumulative response and of realized heritability.

## Sources

- [B. Walsh and M. Lynch, Evolution and Selection of Quantitative Traits, Oxford University Press (2018)](https://doi.org/10.1093/oso/9780198830870.001.0001)
- W. G. Hill, *Variation in response to selection*, in Proceedings of the International Conference on Quantitative Genetics, Iowa State University Press (1977), 343–365.
