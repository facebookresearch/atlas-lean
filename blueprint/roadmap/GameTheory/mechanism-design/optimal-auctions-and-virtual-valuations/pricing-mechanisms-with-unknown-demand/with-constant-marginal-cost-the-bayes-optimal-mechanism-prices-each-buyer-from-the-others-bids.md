# With constant marginal cost the Bayes optimal mechanism prices each buyer from the others’ bids

In the setting of [virtual valuations with correlated values](virtual-valuations-with-correlated-values.md) with cost $C(X) = cX$, a deterministic pricing mechanism with zero subsidies and pricing rule

$$p_i(v_{-i}) \in \arg\max_{p \in [0, \bar v)} (p - c)\,\big[1 - \hat F_i(p \mid v_{-i})\big],$$

chosen measurably, is a Bayes optimal mechanism among deterministic ex post mechanisms, whenever these maximizers exist. The page restricts the comparison to deterministic ex post mechanisms; the source's Proposition 4 states the result for the Bayes optimal ex post mechanism without this restriction (see [Pricing from others’ bids is optimal among all ex post mechanisms](pricing-from-others-bids-among-all-ex-post-mechanisms.md)).

## Proof sketch

Every deterministic ex post mechanism is a pricing mechanism. With linear cost the profit is the sum over buyers of $t_i - c\,x_i$, and conditional on $v_{-i}$ the expected contribution of buyer $i$ is $(p_i(v_{-i}) - c)\,[1 - \hat F_i(p_i(v_{-i}) \mid v_{-i})]$ $- s_i(v_{-i})$, the event $v_i = p_i(v_{-i})$ aside, which has conditional probability zero when the conditional distribution has a density. This is maximized for each $v_{-i}$ by $s_i = 0$ and the stated price.

## Depends on

- [Virtual valuations with correlated values](virtual-valuations-with-correlated-values.md)

## Proof depends on

- [Ex post mechanisms are pricing mechanisms](ex-post-mechanisms-are-pricing-mechanisms.md)
- [Pricing from others’ bids is optimal among all ex post mechanisms](pricing-from-others-bids-among-all-ex-post-mechanisms.md)

## Sources

- Ilya Segal, "Optimal Pricing Mechanisms with Unknown Demand", American Economic Review 93(3) (2003), 509–529, doi:10.1257/000282803322156963 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/pricing.pdf), Section III.A, Proposition 4 and equation (8) (pp. 517–518).
