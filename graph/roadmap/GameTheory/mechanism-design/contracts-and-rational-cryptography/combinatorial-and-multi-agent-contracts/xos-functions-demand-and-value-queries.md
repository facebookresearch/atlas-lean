# XOS valuations

Let $M$ be a set of goods and let $v$ assign a real value $v(S)$ to every finite bundle $S \subseteq M$. Then $v$ is **XOS** if every bundle $S$ has a supporting nonnegative additive clause: a function $w : M \to \mathbb{R}$ with $w_j \ge 0$ for every good $j$, such that $\sum_{j \in T} w_j \le v(T)$ for every finite bundle $T$ and $\sum_{j \in S} w_j = v(S)$.

## Remarks

Over a finite set of goods, $v$ is XOS exactly when it is the pointwise maximum of a finite nonempty family of nonnegative additive functions ([XOS valuations are maxima of finitely many nonnegative additive clauses](../../combinatorial-auctions/is-xos-iff-eq-sup.md)). Related results and notions have pages of their own:

- [An XOS valuation is normalized](../../combinatorial-auctions/map-empty.md), [monotone](../../combinatorial-auctions/monotone.md) and [subadditive](../../combinatorial-auctions/subadditive.md);
- [Normalized monotone valuations with diminishing marginal values are XOS](../../combinatorial-auctions/is-xos-of-diminishing-marginal.md);
- [Value queries](../../combinatorial-auctions/value-query.md), [demand queries](../../combinatorial-auctions/demand-query.md), [correct demand answers](../../combinatorial-auctions/is-demand.md) and [bundle demand at item prices](../../combinatorial-auctions/demand.md).

The linked demand model permits arbitrary real item prices.

The source's claims beyond the statement above. Lehmann, Lehmann and Nisan define the finite class by applying their XOR operation to additive valuations (Definition 10 and §3.2, item 5).

## Sources

- B. Lehmann, D. Lehmann and N. Nisan, "Combinatorial auctions with decreasing marginal utilities", Games and Economic Behavior 55(2) (2006), 270–296; read in arXiv:cs/0202015v2, Definition 10 and §3.2, item 5.
