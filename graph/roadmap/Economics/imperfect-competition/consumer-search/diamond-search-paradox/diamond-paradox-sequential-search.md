# Diamond's paradox in sequential consumer search

Any positive search cost, however small, lets every firm charge the monopoly price. Precisely, in the [sequential consumer search market](sequential-consumer-search-market.md) with $n\ge2$ firms and search cost $s\gt 0$, a price vector $(p_1,\dots,p_n)$ is an equilibrium if and only if

$$p_1=p_2=\dots=p_n=v.$$

In equilibrium every consumer buys from the first firm sampled and consumer surplus is zero, for every $n$ and every $s\gt 0$.

## Depends on

- [Sequential consumer search market](sequential-consumer-search-market.md)

## Proof

Let $\underline p=\min_jp_j$ in a candidate equilibrium and put $p'=\min\{\underline p+s,\,v\}$.

1. **Stopping rule.** Every other firm charges at least $\underline p$, so a consumer holding an offer at price $p\le p'$ saves at most $p-\underline p\le s$ by searching further and gets $v-p\ge0$ by buying; with ties broken toward stopping, the consumer buys. So every consumer who reaches a firm has rejected only prices above $p'$.
2. **No price below $v$.** Suppose $\underline p\lt v$, so $p'\gt \underline p$, and let firm $k$ charge $\underline p$. Consumers do not see $k$'s price before visiting it, so a deviation by $k$ to $p'$ does not change which consumers visit $k$. By step 1 each visitor buys at $p'$: earlier offers all exceed $p'$, further search saves at most $s$, and $v-p'\ge0$. Firm $k$ keeps all its sales, which are at least the mass $1/n$ of first visitors, at a strictly higher price, so the deviation is profitable. Hence $\underline p\ge v$.
3. **No price above $v$.** A firm charging more than $v$ sells nothing. If it charges $v$ instead, its first visitors face only prices at least $v$ elsewhere, so they buy, and it earns $(v-c)/n\gt 0$. Hence all prices equal $v$.
4. **Existence.** If all firms charge $v$, every consumer buys at the first firm sampled. A firm that lowers its price is still visited only by its first visitors, so it sells the same amount at a lower price; a firm that raises its price sells nothing. Neither deviation pays. $\blacksquare$

## Sources

- Peter A. Diamond, *A Model of Price Adjustment*, *Journal of Economic Theory* 3(2):156–168, 1971, [doi:10.1016/0022-0531(71)90013-5](https://doi.org/10.1016/0022-0531(71)90013-5), for the original result; no section or page locator is given because the article was not read (not read; unverified).
- Dale O. Stahl II, *Oligopolistic Pricing with Sequential Consumer Search*, *The American Economic Review* 79(4):700–712, 1989, [ideas.repec.org](https://ideas.repec.org/a/aea/aecrev/v79y1989i4p700-712.html), p. 700 (if search costs are bounded above zero, the unique Nash equilibrium is the monopoly price, the Diamond result) and p. 705 (in the model of pp. 700–701 with no zero-search-cost consumers, each store's expected profit is its monopoly revenue divided by $N$, so the unique equilibrium has every store charging the monopoly price).
- Economic Sciences Prize Committee of the Royal Swedish Academy of Sciences, *Markets with Search Frictions*, Scientific Background on the Sveriges Riksbank Prize in Economic Sciences in Memory of Alfred Nobel 2010, [nobelprize.org](https://www.nobelprize.org/uploads/2018/06/advanced-economicsciences2010.pdf), Section 2.1, for Diamond's result that with any positive search cost the unique equilibrium has every seller charging the monopoly price, which with unit demand at value $v$ is the reservation value, and for the deviation argument of step 2: a price slightly above a price below the monopoly price, by less than the search cost, keeps every buyer who visits.
