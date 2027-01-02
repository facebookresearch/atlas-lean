# Menu size and revenue approximation

For every number of items $n$ and every $0 < \varepsilon < 1$ there is a finite menu size $C(n, \varepsilon)$ such that, whatever the independent distributions $F_1, \dots, F_n$ of one additive buyer's item values on $\mathbb{R}_+$, finite menus with at most $C(n, \varepsilon)$ entries besides the null entry earn, in the supremum, at least $(1 - \varepsilon)$ times the optimal revenue, with $(1 - \varepsilon) \cdot \infty = \infty$. The supports may be unbounded and no moment is assumed.

## Idea

The optimal mechanism for several independent items may need a continuum of menu entries, yet a bounded number of entries loses only a small fraction of its revenue. The source's proof discards types with two or more high values, which by independence carry little revenue; it then makes every expensive entry sell a single item, trims those entries to at most two per item using Myerson's analysis of one item, and rounds the cheap entries to finitely many. For $n\ge2$ the construction bounds the menu size by $(\log n / \varepsilon)^{O(n)}$; one item only needs a posted price in the supremum. Against the revenue of selling the items separately, a weaker benchmark, polynomially many entries suffice for every fixed $\varepsilon$; against the optimal revenue with loss $1/n$, exponentially many are needed. Whether polynomial menus suffice against the optimal revenue for every fixed $\varepsilon$ is the question the source poses as its Open Problem 1.6: see [Menu-size complexity of revenue approximation](../../menu-size-complexity-of-revenue-approximation.md).

## Statements

- [Bounded menus approximate the optimal revenue](bounded-menus-approximate-optimal-revenue.md): the main statement.
- [Menu-size-restricted revenue and the revenue approximation complexity](revenue-approximation-complexity.md): mechanisms, finite menus, $\mathrm{Rev}_C$, $\mathrm{Rev}$ and $C(n, \varepsilon)$.
- [Subdomain and finite-cover revenue bounds](subdomain-and-cover-revenue-bounds.md): weighted optimal revenues on nested measurable sets and finite covers.
- [At most one high value](at-most-one-high-value.md)
- [Rounding the cheap part of a menu](rounding-the-cheap-part-of-a-menu.md): the last step of the main proof, with an explicit count.
- [Polynomial menus capture a constant fraction of optimal revenue](polynomial-menus-for-a-constant-fraction.md): a guarantee for some constant fraction, not an arbitrary target fraction.
- [Polynomial menus approximate the revenue of selling separately](polynomial-menus-approximate-separate-selling.md): a polynomial bound against a weaker benchmark.
- [Partitioning positive weights for item pricing](partitioning-positive-weights-for-item-pricing.md): how the separate-selling approximation groups items within a nondense price bucket.
- [Selling disjoint groups of items with separate menus](selling-disjoint-groups-with-separate-menus.md): menus for disjoint groups of items combine, used in the polynomial bound.
- [Exponentially many entries are needed when the loss is 1/n](exponential-menus-for-loss-one-over-n.md): the lower bound when the loss shrinks with $n$.

## Sources

- Moshe Babaioff, Yannai A. Gonczarowski and Noam Nisan, "The menu-size complexity of revenue approximation", Games and Economic Behavior 134 (2022), 281–307, doi:10.1016/j.geb.2021.03.001; also arXiv:1604.06580v4. <https://arxiv.org/abs/1604.06580v4>
