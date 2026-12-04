# With known demand the optimal mechanism is a reservation supply curve, general support

In the model of [selling units to buyers with unit demand](selling-units-to-buyers-with-unit-demand.md), let the valuations be independent draws from a known distribution $F$ on $[0, \bar v)$, with $\bar v = \infty$ allowed, a positive continuous density $f$, and a finite mean, assumed here. Let the marginal revenue function $m(v) = v - (1 - F(v))/f(v)$ be strictly increasing, assumed here, and let $C$ be convex. Let $S(X)$ be the valuation at which $m$ equals $C(X) - C(X - 1)$, taken as $0$ when this incremental cost is at most $\lim_{v \to 0} m(v)$ and as $\bar v$ when it is at least $\sup m$. Then every optimal mechanism, under either ex post or interim constraints, serves buyers in descending order of their valuations while these exceed $S(X)$, up to profiles of probability zero, and in the optimal ex post mechanism losers pay nothing and all winners pay $\max\{S(X^*), v_{(X^*+1)}\}$. The [bounded-support version](with-known-demand-the-optimal-mechanism-is-a-reservation-supply-curve.md) is the special case of a bounded interval on whose closure the density is continuous and positive.

## Depends on

- [Selling units to buyers with unit demand](selling-units-to-buyers-with-unit-demand.md)

## Proof depends on

- [With known demand the optimal mechanism is a reservation supply curve](with-known-demand-the-optimal-mechanism-is-a-reservation-supply-curve.md)
- [Myerson's lemma for single-parameter environments with general supports](../../single-parameter-auctions/vcg-with-monopoly-reserves/myersons-lemma-for-single-parameter-environments-with-general-supports.md)

## Expansion

The provider is Myerson's revenue identity, the single-buyer case of the [general-support Myerson lemma](../../single-parameter-auctions/vcg-with-monopoly-reserves/myersons-lemma-for-single-parameter-environments-with-general-supports.md), for a buyer whose valuation has a positive continuous density on $[0, \bar v)$ with $\bar v \le \infty$ and a finite mean: for a Bayesian incentive-compatible single-buyer mechanism, expected payment equals expected virtual surplus minus the utility of type $0$. The bounded-interval provider states it on a closed bounded interval with a density continuous and positive there. With it, the proof of the bounded-support version applies unchanged.

## Sources

- Ilya Segal, "Optimal Pricing Mechanisms with Unknown Demand", American Economic Review 93(3) (2003), 509–529, doi:10.1257/000282803322156963 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/pricing.pdf), Section II.B, Proposition 1 (p. 514).
