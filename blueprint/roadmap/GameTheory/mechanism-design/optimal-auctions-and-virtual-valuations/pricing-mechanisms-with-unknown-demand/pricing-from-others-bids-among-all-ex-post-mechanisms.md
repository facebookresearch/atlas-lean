# Pricing from others’ bids is optimal among all ex post mechanisms

In the setting of [virtual valuations with correlated values](virtual-valuations-with-correlated-values.md) with $C(X) = cX$, valuations on $[0, \bar v)$, $\bar v = \infty$ allowed, finite means, and for every $i$ and $v_{-i}$ a conditional distribution $\hat F_i(\cdot \mid v_{-i})$ with a positive continuous density, assumed here, suppose that for every $i$ and $v_{-i}$ the function $p \mapsto (p - c)[1 - \hat F_i(p \mid v_{-i})]$ has a maximizer on $[0, \bar v)$ and that $p_i(v_{-i})$ is a measurable selection of maximizers, both assumed here. Then the pricing mechanism with pricing rules $p_i$ and zero subsidies is a Bayes optimal mechanism among all ex post mechanisms, randomized ones included. The [deterministic version](with-constant-marginal-cost-the-bayes-optimal-mechanism-prices-each-buyer-from-the-others-bids.md) is the special case restricted to deterministic mechanisms.

## Depends on

- [Virtual valuations with correlated values](virtual-valuations-with-correlated-values.md)

## Proof depends on

- [With constant marginal cost the Bayes optimal mechanism prices each buyer from the others’ bids](with-constant-marginal-cost-the-bayes-optimal-mechanism-prices-each-buyer-from-the-others-bids.md)
- [With constant marginal cost a posted price is optimal, general support](posted-price-optimality-with-general-support.md)

## Expansion

The missing provider is the [general-support posted-price result](posted-price-optimality-with-general-support.md) applied, for each $v_{-i}$, to the conditional distribution $\hat F_i(\cdot \mid v_{-i})$: with linear cost the seller's problem separates across buyers, and for fixed $v_{-i}$ a dominant-strategy incentive-compatible and ex post individually rational mechanism for buyer $i$, randomized or not, is a single-buyer mechanism to which that result applies.

## Sources

- Ilya Segal, "Optimal Pricing Mechanisms with Unknown Demand", American Economic Review 93(3) (2003), 509–529, doi:10.1257/000282803322156963 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/pricing.pdf), Section III.A, Proposition 4 and equation (8) (pp. 517–518).
