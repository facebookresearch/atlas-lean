# Virtual valuations with correlated values

In the model of [selling units to buyers with unit demand](selling-units-to-buyers-with-unit-demand.md), let the valuations have an arbitrary joint distribution, for example independent draws from a distribution $F(\cdot \mid \theta)$ with the parameter $\theta$ unknown and drawn from a prior, so that they are correlated from the seller's viewpoint. Let $\hat F_i(\cdot \mid v_{-i})$ and $\hat f_i(\cdot \mid v_{-i})$ be the conditional distribution and density of $v_i$ given the others' valuations. Buyer $i$'s *virtual valuation* is

$$m_i(v) = v_i - \frac{1 - \hat F_i(v_i \mid v_{-i})}{\hat f_i(v_i \mid v_{-i})},$$

which depends on the others' valuations, and the *virtual surplus* of an allocation is $J(x, v) = \sum_i m_i(v)\,x_i - C(\sum_i x_i)$. A *Bayes optimal ex post mechanism* maximizes the seller's expected profit among ex post mechanisms.

## Depends on

- [Selling units to buyers with unit demand](selling-units-to-buyers-with-unit-demand.md)

## Proof depends on

None.

## Sources

- Ilya Segal, "Optimal Pricing Mechanisms with Unknown Demand", American Economic Review 93(3) (2003), 509–529, doi:10.1257/000282803322156963 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/pricing.pdf), Section III.A, equation (7) (p. 517).
