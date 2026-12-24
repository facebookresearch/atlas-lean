# A primal–dual algorithm computes linear Fisher market equilibria in polynomial time

Consider a [linear Fisher market](../../fisher-markets/linear-model/linear-fisher-market.md) with a set $A$ of $n$ goods, each in unit supply, and a finite set $B$ of buyers, in which every utility rate $u_{ij}$ and every budget $e_i$ is a nonnegative integer, every budget is positive, and every good has a buyer with $u_{ij} > 0$. Prices $p$ are *market clearing* when each buyer can be given a bundle that maximizes her utility among the bundles she can afford at $p$ so that no good is in surplus or in deficiency. Let $U = \max_{i,j} u_{ij}$ and $M = \sum_i e_i$.

**Theorem.** There is an algorithm that, on every such market, finds market clearing prices using $O\bigl(n^4 (\log n + n \log U + \log M)\bigr)$ [maximum-flow](../../../../GraphTheory/matchings-and-flows/network-flows/max-flow-min-cut-theorem/max-flow-min-cut.md) computations, each on a network with the goods and buyers as nodes; in particular it runs in time polynomial in the size of the market.

## Depends on

- [Linear Fisher market](../../fisher-markets/linear-model/linear-fisher-market.md)
- [Equilibrium of a linear Fisher market](../../fisher-markets/linear-model/market-equilibrium.md)
- [Max-flow min-cut theorem](../../../../GraphTheory/matchings-and-flows/network-flows/max-flow-min-cut-theorem/max-flow-min-cut.md)

## Proof depends on

- [Eisenberg–Gale convex program for linear Fisher markets](../../fisher-markets/eisenberggale-convex-program-for-linear-fisher-markets.md)
- [Max-flow min-cut theorem](../../../../GraphTheory/matchings-and-flows/network-flows/max-flow-min-cut-theorem/max-flow-min-cut.md)
- [The Invariant is a Hall condition](the-invariant-is-a-hall-condition.md)
- [Goods outside a tight set keep an equality edge](goods-outside-a-tight-set-keep-an-equality-edge.md)

## Proof sketch

The algorithm is a primal–dual method for the [Eisenberg–Gale convex program](../../fisher-markets/eisenberggale-convex-program-for-linear-fisher-markets.md). It starts from low prices, at which the buyers cannot spend all their money, and keeps the invariant that the goods can be sold out through the equality subgraph, the edges $(j, i)$ with $u_{ij}/p_j$ maximal for buyer $i$. It raises the prices of goods in a chosen set until a set of goods becomes tight or a new edge enters the equality subgraph; prices at the end of a phase are rationals with denominator at most $n U^n$. Balanced flows, which equalize the buyers' surplus money as far as possible, make the surplus shrink geometrically over phases, which gives the bound. The proof uses minimum cuts through the max-flow min-cut theorem linked above. The source's proof proceeds through the network and its invariant (Lemma 5.1, stated as [the Invariant is a Hall condition](the-invariant-is-a-hall-condition.md), Lemma 5.2, stated as [goods outside a tight set keep an equality edge](goods-outside-a-tight-set-keep-an-equality-edge.md), and Lemma 6.4), the price-raising phases and the denominators of their end prices (Lemmas 7.1 and 7.2), and the geometric decrease of the surplus under balanced flows (Section 8, Theorem 8.12).

## Sources

- N. R. Devanur, C. H. Papadimitriou, A. Saberi and V. V. Vazirani, "Market equilibrium via a primal–dual algorithm for a convex program", *Journal of the ACM* 55(5), Article 22, 2008, <https://doi.org/10.1145/1411509.1411512>: Section 2 (the model, the integrality normalization and the Eisenberg–Gale program), Sections 5–7 (the network, Lemmas 5.1, 6.4, 7.1 and 7.2) and Section 8 (balanced flows, Algorithm 2, Theorem 8.12). Locators are to the published article, read from the copy on the fourth author's university page.
