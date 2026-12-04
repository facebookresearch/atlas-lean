# Virtual surplus maximization with correlated values in general

In the setting of [virtual valuations with correlated values](virtual-valuations-with-correlated-values.md), let the valuations on $[0, \bar v)$, $\bar v = \infty$ allowed, have a joint density with finite means and, for every $i$ and $v_{-i}$, a conditional density $\hat f_i(\cdot \mid v_{-i})$ that is continuous and positive on $[0, \bar v)$ and jointly measurable, assumed here. Suppose (i) each $m_i(v)$ is strictly increasing in $v_i$, assumed here; (ii) $m_i(v) \ge m_j(v)$ implies $m_i(v'_i, v_{-i}) > m_j(v'_i, v_{-i})$ for all $v'_i > v_i$; and (iii) $C$ is convex. Then the mechanism that serves buyers in descending order of their virtual valuations while these exceed the incremental cost, in which losers pay nothing and a winner's price satisfies equation (9), is a Bayes optimal ex post mechanism, and every Bayes optimal ex post mechanism has its allocation at almost every profile. The [bounded-support version](the-bayes-optimal-ex-post-mechanism-maximizes-virtual-surplus.md) is the special case in which the conditional densities are continuous and positive on a closed bounded interval.

## Depends on

- [Virtual valuations with correlated values](virtual-valuations-with-correlated-values.md)

## Proof depends on

- [The Bayes optimal ex post mechanism maximizes virtual surplus](the-bayes-optimal-ex-post-mechanism-maximizes-virtual-surplus.md)
- [Myerson's lemma for single-parameter environments with general supports](../../single-parameter-auctions/vcg-with-monopoly-reserves/myersons-lemma-for-single-parameter-environments-with-general-supports.md)

## Expansion

The provider is Myerson's revenue identity, the single-buyer case of the [general-support Myerson lemma](../../single-parameter-auctions/vcg-with-monopoly-reserves/myersons-lemma-for-single-parameter-environments-with-general-supports.md), for each conditional distribution, a valuation with a positive continuous density on $[0, \bar v)$ with $\bar v \le \infty$ and a finite mean: for a Bayesian incentive-compatible single-buyer mechanism, expected payment equals expected virtual surplus minus the utility of type $0$. The bounded-interval provider states it on a closed bounded interval with a density continuous and positive there. With it, the proof of the bounded-support version applies, conditionally on $v_{-i}$.

## Sources

- Ilya Segal, "Optimal Pricing Mechanisms with Unknown Demand", American Economic Review 93(3) (2003), 509–529, doi:10.1257/000282803322156963 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/pricing.pdf), Section III.A, Proposition 5 and equation (9) (p. 518).
