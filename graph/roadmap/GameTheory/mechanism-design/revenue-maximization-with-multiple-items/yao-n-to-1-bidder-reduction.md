# Yao: Best-Guess reduction and constant-factor simple auctions for independent items

For n additive bidders and k items with independent item distributions, the better of the Best-Guess reduction, which runs one exclusive single-bidder auction per bidder, and per-item Vickrey auctions earns at least 1/9 of the optimal DSIC revenue; a deterministic variant earns 1/69, and with all nk values independent the BIC optimum is at most 9 times the DSIC one.

**Theorem (Yao, 2015).** There are $n \ge 2$ bidders and $k \ge 1$ items (with a single bidder there is no competing bid, so neither the thresholds $\beta$ nor the second largest values below exist, and the statement is not made for $n = 1$); bidder $i$ has additive values $x_i = (x_i^1, \dots, x_i^k) \in [0, \infty)^k$, and the value matrix $x = (x_i^j)$ is drawn from a distribution $F$ on $[0, \infty)^{nk}$. A mechanism assigns item $j$ to bidder $i$ with probability $q_i^j(x)$, $\sum_i q_i^j(x) \le 1$, and charges payments $s_i(x)$. Let $\mathrm{REV}(F)$ be the supremum of expected revenue over dominant-strategy individually rational and incentive compatible (DSIR, DSIC) mechanisms, $\mathrm{REV}_{\mathrm{Bayesian}}(F)$ the supremum over Bayesian IR and IC mechanisms, and $\mathrm{DREV}(F)$ the supremum over deterministic DSIR, DSIC mechanisms (values in $[0, \infty]$). Let $X^{[2nd]} = \sum_j X^{j[2nd]}$, where $X^{j[2nd]}$ is the second largest value for item $j$, so $\mathbb E[X^{[2nd]}]$ is the revenue of selling each item by a Vickrey second-price auction. For a single bidder with value distribution $L$ on $[0, \infty)^k$ and a threshold vector $\beta$, a mechanism is *$\beta$-exclusive* if it never allocates item $j$ when the bid on $j$ is at most $\beta^j$. In the *Best-Guess reduction*, the seller runs, for each bidder $i$, a revenue-optimal IR and IC $\beta$-exclusive single-bidder mechanism for the conditional distribution of $x_i$ given $x_{-i}$, with $\beta^j = \max_{i' \ne i} x_{i'}^j$; its expected revenue is $\mathrm{BGR}(F)$. Suppose the items are independent, $F = F^1 \times \dots \times F^k$, where $F^j$ is the joint distribution of the $n$ values for item $j$ (values for one item may be correlated across bidders). Then:

1. the Best-Guess reduction is DSIR and DSIC, and $\max\{\mathrm{BGR}(F), \mathbb E[X^{[2nd]}]\} \ge \frac19 \mathrm{REV}(F)$; more generally, if each bidder's exclusive mechanism earns at least $1/\alpha$ of the optimal exclusive revenue, the better of the resulting mechanism and the per-item Vickrey auctions earns at least $\frac{1}{8\alpha + 1}\mathrm{REV}(F)$;
2. replacing each exclusive mechanism by a deterministic bundling mechanism gives a deterministic DSIR, DSIC mechanism with $\alpha = 8.5$, hence $\mathrm{DREV}(F) \ge \frac{1}{69}\mathrm{REV}(F)$;
3. if all $nk$ values are independent, $F = \bigotimes_{i,j} F_{ij}$, then $\mathrm{REV}_{\mathrm{Bayesian}}(F) \le 9\, \mathrm{REV}(F)$.

Revenues are suprema in $[0, \infty]$ and the inequalities are read there (no integrability is assumed, and an optimal mechanism need not exist; near-optimal mechanisms are used when a supremum is not attained). The distributions are arbitrary (regular or not), and no Myerson-type or reserve-price benchmark is involved; the choice between the two candidate mechanisms depends only on $F$, not on the reports. In the Vickrey auctions ties are broken by any fixed rule, and in the reduction an item whose highest bid is tied is not allocated.

## Expansion

The key single-bidder statement (the $\beta$-Exclusion Theorem, Theorem 1 of the source) says that for independent items the optimal $\beta$-exclusive revenue is at least $\frac18$ of the optimal $\beta$-adjusted revenue, in which the revenue a general IC mechanism earns from allocating items of value at most $\beta^j$ is discounted by those values. For an arbitrary $F$, the optimal DSIC revenue is at most the sum over bidders of their optimal adjusted revenues (with $\beta$ the highest competing bids) plus the Vickrey revenue $\mathbb E[X^{[2nd]}]$ (Theorem 5.1); combining this with the $\beta$-Exclusion Theorem gives $\mathrm{REV} \le 8\,\mathrm{BGR} + \mathbb E[X^{[2nd]}] \le 9 \max\{\cdot\}$. Truthfulness holds because bidder $i$'s auction depends on the others' bids only through the threshold and the conditional distribution, which bidder $i$ cannot affect, and exclusivity ensures each item goes only to its unique highest bidder.

For item 3, a BIC mechanism with independent bidders induces for each bidder an IC single-bidder mechanism by averaging over the others, and its revenue is bounded by the adjusted revenues plus the revenue of selling each item separately and optimally, and the source combines this bound (Theorem 8.1) with its DSIC analysis to obtain the factor $9$.

Key unstated prerequisites needed before this node is ready for formalization:

- Single-bidder multi-item mechanisms, IR and IC, and the revenue functionals REV, REV with $\beta$-exclusion and REV with $\beta$-adjustment.
- The $\beta$-Exclusion Theorem for independent items, with constant $1/8$, and the bundling bound used for the deterministic version.
- Conditioning on the other bidders' values: regular conditional distributions of $x_i$ given $x_{-i}$ for general distributions on $[0,\infty)^{nk}$.
- Suprema of revenue that may be infinite or not attained, so that all inequalities are read in $[0, \infty]$.

## Depends on

None.

## Proof depends on

- [The better of selling separately and grand bundling is a 6-approximation](../optimal-auctions-and-virtual-valuations/multi-item-revenue-maximization/max-srev-brev-six-approximation.md)

## Sources

- Andrew Chi-Chih Yao, "An n-to-1 Bidder Reduction for Multi-item Auctions and its Applications", *Proceedings of the Twenty-Sixth Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2015)*, 2015, 92–109, [https://doi.org/10.1137/1.9781611973730.8](https://doi.org/10.1137/1.9781611973730.8) (main theorems).
- Andrew Chi-Chih Yao, "An n-to-1 Bidder Reduction for Multi-item Auctions and its Applications", [arXiv:1406.3278v3](https://arxiv.org/abs/1406.3278v3) (Section 2 for the model, DSIC/BIC and REV; Definition 2.1 for β-exclusive mechanisms; Theorems 1–4 and the Corollaries in Section 3; Theorems 5.1–5.2 in Section 5; Theorem 8.1 in Section 8; numbering of this version).
