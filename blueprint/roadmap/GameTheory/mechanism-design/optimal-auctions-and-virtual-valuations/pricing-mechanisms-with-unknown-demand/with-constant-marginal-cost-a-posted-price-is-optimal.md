# With constant marginal cost a posted price is optimal

In the model of [selling units to buyers with unit demand](selling-units-to-buyers-with-unit-demand.md) with valuations drawn independently from a known $F$ and cost $C(X) = cX$, let $\pi(p) = (p - c)(1 - F(p))$ and let $p^*$ maximize $\pi$ on $[0, \bar v]$, with $\pi^* = \pi(p^*)$. Then for every buyer and every interim mechanism, randomized ones included, the expected payment of the buyer minus $c$ times his expected allocation is at most $\pi^*$; hence the posted price $p^*$, which earns $n\pi^*$, is optimal among all interim mechanisms, without any assumption on the virtual valuation. Values are taken here to lie in a bounded interval $[0, \bar v]$, with a density continuous and positive on $[0, \bar v]$; the source allows $\bar v = \infty$.

## Proof sketch

Fix buyer $i$ with interim allocation $Q(v_i) \in [0, 1]$ and payment $P(v_i)$. Bayesian incentive compatibility makes $Q$ nondecreasing, and Myerson's revenue identity with interim individual rationality gives $\mathbb{E}[P] - c\,\mathbb{E}[Q]$ $\le \int_0^{\bar v} (m(v) - c)\,Q(v)\,f(v)\,dv$ with the virtual valuation $m$. Write $Q(v) = \int_0^1 \mathbf{1}\{Q(v) > u\}\,du$; each set $\{v : Q(v) > u\}$ is an interval with left endpoint some $t(u)$, so by Fubini's theorem the right side is $\int_0^1 \int_{t(u)}^{\bar v} (m - c) f\,dv\,du$. Since $m(v) f(v) = v f(v) - (1 - F(v))$, which is $-\tfrac{d}{dv}[v(1 - F(v))]$, the inner integral is $(t(u) - c)(1 - F(t(u))) = \pi(t(u)) \le \pi^*$. A posted price $p^*$ attains $\pi^*$ on every buyer.

## Depends on

- [Selling units to buyers with unit demand](selling-units-to-buyers-with-unit-demand.md)

## Proof depends on

- [Myerson's revenue identity (4.10)](../integral-payment-mul-density.md)
- [Virtual surplus density](../virtual-value-mul-density.md)
- [Monotonicity of incentive-compatible allocations](../../myerson-s-lemma-and-revenue-equivalence/allocation-monotone-on.md)
- [With constant marginal cost a posted price is optimal, general support](posted-price-optimality-with-general-support.md)

## Sources

- Ilya Segal, "Optimal Pricing Mechanisms with Unknown Demand", American Economic Review 93(3) (2003), 509–529, doi:10.1257/000282803322156963 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/pricing.pdf), Section II.C, equation (4) and Proposition 2 with its proof (p. 515).
