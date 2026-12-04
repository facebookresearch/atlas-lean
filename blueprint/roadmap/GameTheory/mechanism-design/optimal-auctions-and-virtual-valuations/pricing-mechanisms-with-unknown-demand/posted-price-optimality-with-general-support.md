# With constant marginal cost a posted price is optimal, general support

In the model of [selling units to buyers with unit demand](selling-units-to-buyers-with-unit-demand.md), let the valuations be independent draws from a known distribution $F$ on $[0, \bar v)$, $\bar v = \infty$ allowed, with a positive continuous density and a finite mean, assumed here, and let $C(X) = cX$. Let $p^*$ be a maximizer of $(p - c)(1 - F(p))$ on $[0, \bar v)$, assumed here to exist. Then posting $p^*$ is an optimal mechanism among all interim mechanisms. The [bounded-support version](with-constant-marginal-cost-a-posted-price-is-optimal.md) is the special case of a bounded interval on whose closure the density is continuous and positive.

## Depends on

- [Selling units to buyers with unit demand](selling-units-to-buyers-with-unit-demand.md)

## Proof depends on

- [With constant marginal cost a posted price is optimal](with-constant-marginal-cost-a-posted-price-is-optimal.md)
- [Myerson's lemma for single-parameter environments with general supports](../../single-parameter-auctions/vcg-with-monopoly-reserves/myersons-lemma-for-single-parameter-environments-with-general-supports.md)

## Expansion

The provider is Myerson's revenue identity, the single-buyer case of the [general-support Myerson lemma](../../single-parameter-auctions/vcg-with-monopoly-reserves/myersons-lemma-for-single-parameter-environments-with-general-supports.md), for a buyer whose valuation has a positive continuous density on $[0, \bar v)$ with $\bar v \le \infty$ and a finite mean: for a Bayesian incentive-compatible single-buyer mechanism, expected payment equals expected virtual surplus minus the utility of type $0$. The bounded-interval provider states it on a closed bounded interval with a density continuous and positive there. With it, the layer-cake argument of the bounded-support version applies, using $\lim_{v \to \bar v} v(1 - F(v)) = 0$, which follows from the finite mean.

## Sources

- Ilya Segal, "Optimal Pricing Mechanisms with Unknown Demand", American Economic Review 93(3) (2003), 509–529, doi:10.1257/000282803322156963 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/pricing.pdf), Section II.C, equation (4) and Proposition 2 (p. 515).
