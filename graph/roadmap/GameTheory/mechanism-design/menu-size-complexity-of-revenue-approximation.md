# Menu-size complexity of revenue approximation

For one additive buyer with independent item values, can a polynomial-size menu approximate optimal revenue to any fixed multiplicative accuracy?

## What would settle it

Let $n\ge 1$ be the number of items and let $0<\varepsilon<1$. The revenue approximation complexity $C(n,\varepsilon)$ is the least budget $C$ such that for every product distribution $F$ of the buyer's nonnegative item values,

$$
\mathrm{Rev}_C(F) \ge (1-\varepsilon)\,\mathrm{Rev}(F).
$$

Both quantities $\mathrm{Rev}_C(F)$ and $\mathrm{Rev}(F)$ are suprema of expected revenue over incentive-compatible, individually rational mechanisms. The first allows at most $C$ entries besides the free option of receiving nothing; the second has no size restriction. Both allow lotteries, and $(1-\varepsilon)\cdot\infty=\infty$.

Babaioff, Gonczarowski and Nisan pose the following questions in Open Problem 1.6, stated here for losses between zero and one. In each, fix the loss $\varepsilon$ before letting $n$ grow.

- **Polynomial:** For every $0<\varepsilon<1$, is there an exponent $d(\varepsilon)$ such that $C(n,\varepsilon)=O(n^{d(\varepsilon)})$?
- **Quasi-polynomial:** For every $0<\varepsilon<1$, is there an exponent $d(\varepsilon)$ such that $C(n,\varepsilon)=O(2^{(\log n)^{d(\varepsilon)}})$?

## Depends on

- [Menu-size-restricted revenue and the revenue approximation complexity](optimal-auctions-and-virtual-valuations/menu-size-and-revenue-approximation/revenue-approximation-complexity.md)

## Proof depends on

None.

## Expansion

The source gives [a finite bound for every loss](optimal-auctions-and-virtual-valuations/menu-size-and-revenue-approximation/bounded-menus-approximate-optimal-revenue.md) and [a polynomial bound for some constant fraction of optimal revenue](optimal-auctions-and-virtual-valuations/menu-size-and-revenue-approximation/polynomial-menus-for-a-constant-fraction.md). Its [polynomial bound for arbitrary fixed loss](optimal-auctions-and-virtual-valuations/menu-size-and-revenue-approximation/polynomial-menus-approximate-separate-selling.md) uses the revenue from selling separately as the benchmark. Its [exponential lower bound](optimal-auctions-and-virtual-valuations/menu-size-and-revenue-approximation/exponential-menus-for-loss-one-over-n.md) uses the varying loss $1/n$.

A further expansion needs a source proving or refuting the polynomial bound, the quasi-polynomial bound, or both, with the quantifiers above and optimal revenue as the benchmark. Link the proof prerequisites for each bound the source addresses.

## Status

Babaioff, Gonczarowski and Nisan pose both questions in the version posted on 9 April 2021. This records their questions, not a claim about their present status.

## Sources

- Moshe Babaioff, Yannai A. Gonczarowski and Noam Nisan, *The Menu-Size Complexity of Revenue Approximation* (extended abstract at STOC 2017; journal DOI 10.1016/j.geb.2021.03.001). [Authors’ version, arXiv:1604.06580v4](https://arxiv.org/abs/1604.06580v4), Definitions 1.1–1.2, Theorems 1.1, 1.3 and 1.5, Corollary 1.4 and Open Problem 1.6 (pp. 3–4), Definitions 2.1–2.4 (pp. 9–10) and footnote 31 (p. 28).
