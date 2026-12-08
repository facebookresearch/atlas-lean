# A private single-price auction earns nearly the optimal fixed-price revenue

In an unlimited-supply auction, bidder $i$ has a non-increasing demand curve $b_i : [0, 1] \to \mathbb R_{\ge 0}$ with $p\, b_i(p) \le 1$ for all $p$, and a single price $p \in [0, 1]$ earns revenue $q(b, p) = p \sum_i b_i(p)$. With $\mu$ uniform on $[0, 1]$, the [exponential mechanism](the-exponential-mechanism-over-a-measure-space.md) $\mathcal E_q^\varepsilon$ choosing the price gives $2\varepsilon$-differential privacy and expected revenue at least

$$
\mathrm{OPT} - \frac{3}{\varepsilon} \ln\big( e + \varepsilon^2\, \mathrm{OPT}\, m \big),
$$

where $\mathrm{OPT}$ is the optimal single-price revenue and $m$ the number of items it sells. For unit-demand bidders, as in the [digital goods auction](../digital-goods-auction-and-single-price-benchmarks.md), the mechanism gives $\varepsilon$-differential privacy with the same revenue bound.

## Proof sketch

One bidder changes the revenue at any price by at most $p\, b_i(p) \le 1$, so [privacy](privacy-of-the-exponential-mechanism-over-a-measure-space.md) gives $2\varepsilon$; with unit demand a single bid change moves the revenue at every price in the same direction, giving $\varepsilon$. For revenue, apply [accuracy](accuracy-of-the-exponential-mechanism-over-a-measure-space.md) with $t = \ln(e + \varepsilon^2 \mathrm{OPT}\, m)/\varepsilon$: one may assume $\mathrm{OPT} > t$; prices within $t/m$ below the optimal price still sell at least $m$ items, so $\mu(S_t) \ge t/m$, and $t \ge 1/\varepsilon$ gives the required condition on $t$.

## Depends on

- [The exponential mechanism over a measure space](the-exponential-mechanism-over-a-measure-space.md)
- [Digital goods auction and single-price benchmarks](../digital-goods-auction-and-single-price-benchmarks.md)

## Proof depends on

- [Privacy of the exponential mechanism over a measure space](privacy-of-the-exponential-mechanism-over-a-measure-space.md)
- [Accuracy of the exponential mechanism over a measure space](accuracy-of-the-exponential-mechanism-over-a-measure-space.md)

## Sources

- Frank McSherry and Kunal Talwar, "Mechanism Design via Differential Privacy", 48th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2007), 94–103, doi:10.1109/FOCS.2007.66, Section 1.1, Theorem 1, and Section 4.1, Theorem 9 with its proof (pp. 95, 99).
