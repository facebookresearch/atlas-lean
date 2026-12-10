# Menu-size complexity of revenue approximation

For one additive buyer with independent item values, can a polynomial-size menu approximate optimal revenue to any fixed multiplicative accuracy?

## What would settle it

For every fixed ε with 0 < ε < 1, prove or refute the existence of d(ε) with $C(n,\varepsilon) = O(n^{d(\varepsilon)})$, where $C(n, \varepsilon)$ is the least menu size such that, for all product distributions $F_1 \times \dots \times F_n$ of item values on the nonnegative reals, the supremum of the revenues from one additive buyer of mechanisms with at most that many menu entries, besides the null entry, is at least $(1-\varepsilon)$ times the optimal revenue (both suprema, with $(1-\varepsilon) \cdot \infty = \infty$). Incentive compatibility, individual rationality and lotteries are part of the mechanism model. The source also asks, in the same open problem, whether $C(n, \varepsilon) = O(2^{\log^{d(\varepsilon)} n})$, a quasi-polynomial bound.

## Depends on

- [Menu-size-restricted revenue and the revenue approximation complexity](optimal-auctions-and-virtual-valuations/menu-size-and-revenue-approximation/revenue-approximation-complexity.md)

## Status

The cited sources pose this as an open question in the versions cited; this page does not certify its present status. The supporting open-problem statement is older or its status evidence is incomplete; check later literature before relying on it.

Babaioff, Gonczarowski and Nisan prove that the menu size C(n, ε) is finite for every n and every 0 < ε < 1, with the asymptotic bound $C(n, \varepsilon) \le (\log n/\varepsilon)^{O(n)}$, and pose the polynomial question as Open Problem 1.6. They also prove that polynomially many entries, $n^{d(\varepsilon)}$, suffice for $(1-\varepsilon)$ of the revenue of selling the items separately, and that $C(n, 1/n) \ge 2^{\Omega(n)}$, so the polynomial bound fails when the loss shrinks like $1/n$; the question is posed for a fixed ε.

This page records the cited research question and asserts no theorem or present-status certification.

## Sources

- Moshe Babaioff, Yannai A. Gonczarowski and Noam Nisan, *The Menu-Size Complexity of Revenue Approximation*, arXiv:1604.06580v4 (2021), Theorem 1.1 and Open Problem 1.6. <https://arxiv.org/abs/1604.06580v4>
- Moshe Babaioff, Yannai A. Gonczarowski and Noam Nisan, "The menu-size complexity of revenue approximation", Games and Economic Behavior 134 (2022), 281–307, doi:10.1016/j.geb.2021.03.001, Definitions 1.1 and 1.2, Theorems 1.1, 1.3 and 1.5, Open Problem 1.6 and footnote 34.
