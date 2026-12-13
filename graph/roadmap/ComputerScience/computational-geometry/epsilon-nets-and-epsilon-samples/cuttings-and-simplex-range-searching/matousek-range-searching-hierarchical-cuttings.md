# Matoušek's simplex range searching with hierarchical cuttings

Simplex range searching on n points in fixed dimension d admits a space–query trade-off: with storage m between n and n^d, queries take about n over m to the 1/d times a polylogarithmic factor, ending at O(n^(1−1/d)) for linear and O(log^(d+1) n) for n^d storage.

**Theorem (Matoušek, 1993).** Fix $d \ge 2$. Let $P$ be a set of $n \ge 2$ points in $\mathbb{R}^d$. Points carry weights in a commutative semigroup $(\mathcal{G}, +)$ whose operation takes constant time; a query range $\gamma$ must be answered by $\sum_{p \in P \cap \gamma} w(p)$, or by a distinguished symbol meaning *empty* when $P \cap \gamma = \emptyset$ (a semigroup need not have an identity). Data structures live in the real RAM; queries are answered deterministically and the query bound is worst-case over all simplices. For every $m$ with $n \le m \le n^d$ there is a data structure of size $O(m)$, built in time $O(n^{1+\varepsilon} + m (\log n)^{\varepsilon})$ for any fixed $\varepsilon > 0$, that answers simplex queries in time

$$
O\Bigl(\frac{n}{m^{1/d}} \bigl(1 + \ln \tfrac{m}{n}\bigr)^{d+1}\Bigr).
$$

At $m = n$ this is $O(n^{1-1/d})$ query time with $O(n^{1+\varepsilon})$ preprocessing, and at $m = n^d$ it is $O(\log^{d+1} n)$ query time with $O(n^d (\log n)^{\varepsilon})$ preprocessing. The trade-off is usually printed as $O((n/m^{1/d})\log^{d+1}(m/n))$, which degenerates at $m = n$; the clipped form follows by using, for $n \le m < 2n$, the linear-space structure of the same paper, since then $n/m^{1/d} \ge 2^{-1/d} n^{1-1/d}$, and for $m \ge 2n$ the two forms agree up to a constant factor.

## Expansion

Large storage. Dualize points to hyperplanes. A query halfspace becomes a point, located through Chazelle's hierarchy of cuttings of the dual arrangement; at each visited cell, the points whose dual hyperplanes lie entirely on the correct side of the cell form a precomputed canonical subset with stored total weight, and only the $O(1)$ hyperplanes crossing a finest cell are handled directly. Because the hierarchy has total size $O(r^d)$ rather than $r^{d + \varepsilon}$, $O(n^d)$ storage suffices; a multilevel structure over the $d+1$ halfspaces bounding a simplex costs one logarithmic factor per level.

Linear storage and trade-off. A partition tree built from simplicial partitions with crossing number $O(r^{1-1/d})$, constructed with hierarchical cuttings so that the crossing numbers do not accumulate constant factors across levels, answers queries in $O(n^{1-1/d})$. For intermediate $m$, use the partition tree down to subproblems of size $n'$ with $n'^d$ about $m n'/n$ and attach the large-storage structure there.

Key unstated prerequisites needed before this node is ready for formalization:

- Chazelle's hierarchical cuttings
- Simplicial partitions with crossing number $O(r^{1-1/d})$
- Multilevel data structures and canonical subsets
- Point–hyperplane duality

## Depends on

- [Chazelle's efficient hierarchical cuttings](chazelle-hierarchical-cuttings.md)
- [Point–line duality](../../arrangements-and-duality/point-line-duality.md)

## Proof depends on

- [Chazelle's efficient hierarchical cuttings](chazelle-hierarchical-cuttings.md)
- [Point–line duality](../../arrangements-and-duality/point-line-duality.md)

## Sources

- J. Matoušek, "Range searching with efficient hierarchical cuttings", *Discrete & Computational Geometry* 10(2) (1993), 157–182, [https://doi.org/10.1007/bf02573972](https://doi.org/10.1007/bf02573972) (main theorems: linear-space O(n^{1-1/d}) query, O(n^d)-space O(log^{d+1} n) query, and the space–query trade-off with its preprocessing bound).
- J. Matoušek, "Geometric range searching", *ACM Computing Surveys* 26(4) (1994), 422–461, [https://doi.org/10.1145/197405.197408](https://doi.org/10.1145/197405.197408) (Sections 3–5 and the summary table of simplex range searching bounds).
