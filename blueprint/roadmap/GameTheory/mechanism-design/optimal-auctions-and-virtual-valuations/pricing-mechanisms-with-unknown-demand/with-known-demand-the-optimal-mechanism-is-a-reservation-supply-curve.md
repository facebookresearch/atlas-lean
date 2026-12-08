# With known demand the optimal mechanism is a reservation supply curve

In the model of [selling units to buyers with unit demand](selling-units-to-buyers-with-unit-demand.md), let the valuations be independent draws from a known $F$, let the [virtual valuation](../virtual-value.md) $m(v) = v - (1 - F(v))/f(v)$ (the *marginal revenue function*) be strictly increasing, and let $C : \{0, \dots, n\} \to \mathbb{R}$ be convex. Let $S(X)$ be the valuation at which $m$ equals the incremental cost $C(X) - C(X - 1)$, taken as $0$ or $\bar v$ when the incremental cost lies below $m(0)$ or above $m(\bar v)$: the seller's *reservation supply curve*. Then the pricing mechanism that serves buyers in descending order of their valuations while the valuation of the $X$th-highest bidder $v_{(X)}$ satisfies $v_{(X)} \ge S(X)$, so that the quantity $X^*$ satisfies

$$v_{(X^*)} \ge S(X^*) \text{ if } X^* > 0, \qquad v_{(X^*+1)} \le S(X^*+1) \text{ if } X^* < n,$$

in which losers pay nothing and every winner pays $\max\{S(X^*), v_{(X^*+1)}\}$, is optimal among all interim mechanisms, randomized ones included, and every optimal mechanism has the same allocation for almost every valuation profile. It is the Vickrey–Clarke–Groves mechanism in which the seller reports the incremental cost $S(X)$ instead of $C(X) - C(X - 1)$. Values are taken here to lie in a bounded interval $[0, \bar v]$, with a density continuous and positive on $[0, \bar v]$; the source allows $\bar v = \infty$.

## Proof sketch

For an interim mechanism and buyer $i$, the interim allocation $Q_i(v_i) = \mathbb{E}_{v_{-i}} x_i(v)$ and payment $P_i(v_i) = \mathbb{E}_{v_{-i}} t_i(v)$ form a single-agent mechanism that is incentive compatible on $[0, \bar v]$, so by Myerson's revenue identity $\mathbb{E}[t_i] = \mathbb{E}[m(v_i) x_i(v)] - U_i(0)$ with $U_i(0) \ge 0$. Summing and subtracting the cost, the expected profit is at most $\mathbb{E}[J(x(v), v)]$ with the virtual surplus $J(x, v) = \sum_i m(v_i) x_i - C(\sum_i x_i)$, and averaging over lotteries cannot exceed $\mathbb{E}[\max_x J(x, v)]$. For fixed $v$, among allocations of $X$ units the virtual surplus is largest for the $X$ highest valuations, as $m$ is increasing; adding the $X$th unit changes it by $m(v_{(X)}) - [C(X) - C(X - 1)]$, which decreases in $X$ by convexity, so the maximum is at the quantity described, and it is unique unless some $m(v_{(X)})$ equals an incremental cost or two valuations tie, which has probability zero. This allocation satisfies (M), so by the characterization of ex post mechanisms it is a pricing mechanism whose price to a winner is the least bid that keeps him served: the larger of $S(X^*)$ and the first runner-up's bid. Its losers and type $0$ get zero utility, so it earns $\mathbb{E}[\max_x J]$, and any mechanism earning as much must maximize $J$ for almost every $v$.

## Depends on

- [Selling units to buyers with unit demand](selling-units-to-buyers-with-unit-demand.md)
- [Virtual valuation](../virtual-value.md)

## Proof depends on

- [Ex post mechanisms are pricing mechanisms](ex-post-mechanisms-are-pricing-mechanisms.md)
- [Myerson's revenue identity (4.10)](../integral-payment-mul-density.md)
- [Monotonicity of incentive-compatible allocations](../../myerson-s-lemma-and-revenue-equivalence/allocation-monotone-on.md)
- [With known demand the optimal mechanism is a reservation supply curve, general support](reservation-supply-curve-optimality-with-general-support.md)

## Sources

- Ilya Segal, "Optimal Pricing Mechanisms with Unknown Demand", American Economic Review 93(3) (2003), 509–529, doi:10.1257/000282803322156963 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/pricing.pdf), Section II.A–B, Proposition 1, equations (2)–(3) and footnotes 7 and 10 (pp. 513–514).
