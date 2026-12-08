# The Bayes optimal ex post mechanism maximizes virtual surplus

In the setting of [virtual valuations with correlated values](virtual-valuations-with-correlated-values.md), suppose that (i) each $m_i(v)$ is strictly increasing in $v_i$; (ii) if $m_i(v) \ge m_j(v)$, then $m_i(v'_i, v_{-i}) > m_j(v'_i, v_{-i})$ for all $v'_i > v_i$; and (iii) $C$ is convex. Then the mechanism that serves buyers in descending order of their virtual valuations while these are at least the incremental cost, so that the quantity $X^*$ satisfies

$$m_{(X^*)}(v) \ge C(X^*) - C(X^* - 1) \text{ if } X^* > 0, \qquad m_{(X^*+1)}(v) \le C(X^* + 1) - C(X^*) \text{ if } X^* < n,$$

with $m_{(k)}(v)$ the $k$th-largest virtual valuation, in which losers pay nothing and a winner $i$ pays the price $p_i$ satisfying

$$m_i(p_i, v_{-i}) = \max\big\{C(\hat X_i) - C(\hat X_i - 1),\ m_{(\hat X_i + 1)}(p_i, v_{-i})\big\},$$

with $\hat X_i$ the largest optimal quantity at the profile $(p_i, v_{-i})$, is a Bayes optimal ex post mechanism, randomized ones included, and every Bayes optimal ex post mechanism has the same allocation at almost every profile. A buyer's bid can thus change other buyers' allocations without changing his own. With independent valuations condition (ii) follows from (i), and with valuations drawn independently from a known distribution the mechanism is the [reservation supply curve](with-known-demand-the-optimal-mechanism-is-a-reservation-supply-curve.md). Values are taken here to lie in a bounded interval $[0, \bar v]$; the source allows $\bar v = \infty$. The conditional densities are also taken continuous and positive on $[0, \bar v]$ for every $v_{-i}$, and the joint distribution to have a density.

## Proof sketch

Fix $v_{-i}$. Under dominant-strategy incentive compatibility, buyer $i$'s allocation and payment as functions of $v_i$ form a single-agent mechanism that is incentive compatible on $[0, \bar v]$, and Myerson's revenue identity with the conditional density gives $\mathbb{E}[t_i \mid v_{-i}]$ $= \mathbb{E}[m_i(v)\,x_i(v) \mid v_{-i}] - U_i(0, v_{-i})$ with $U_i(0, v_{-i}) \ge 0$. So the expected profit is at most $\mathbb{E}[\max_x J(x, v)]$. By (iii), as in the independent case, the pointwise maximum serves the buyers with the highest virtual valuations while these are at least the incremental cost. Raising $v_i$ raises $m_i$ by (i) and its rank among the virtual valuations by (ii), so the rule satisfies (M) and is a pricing mechanism whose price to a winner is his least bid that keeps him served; at that bid the seller is indifferent between serving him and either giving his unit to the first runner-up or not producing it, which is the price equation, with $\hat X_i$ the quantity at which he is still served. Ties have probability zero, since by (i) and (ii) for fixed $v_{-i}$ each equality $m_i = m_j$ or $m_i = C(k) - C(k-1)$ holds at most at one $v_i$, so the maximizer is unique almost everywhere and every mechanism attaining the bound agrees with it.

## Depends on

- [Virtual valuations with correlated values](virtual-valuations-with-correlated-values.md)
- [With known demand the optimal mechanism is a reservation supply curve](with-known-demand-the-optimal-mechanism-is-a-reservation-supply-curve.md)

## Proof depends on

- [Ex post mechanisms are pricing mechanisms](ex-post-mechanisms-are-pricing-mechanisms.md)
- [Myerson's revenue identity (4.10)](../integral-payment-mul-density.md)
- [Virtual surplus maximization with correlated values in general](virtual-surplus-maximization-with-correlated-values-in-general.md)

## Sources

- Ilya Segal, "Optimal Pricing Mechanisms with Unknown Demand", American Economic Review 93(3) (2003), 509–529, doi:10.1257/000282803322156963 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/pricing.pdf), Section III.A, Proposition 5 with its proof, equation (9) and footnote 18 (pp. 518–519).
