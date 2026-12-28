# Matoušek's partition theorem: simplicial partitions and near-optimal simplex range searching

Every finite point set in $\mathbb{R}^d$ admits a balanced simplicial partition with hyperplane crossing number $O(r^{1 - 1/d})$, yielding linear-space simplex range searching data structures with query time $O(n^{1 - 1/d} (\log n)^{O(1)})$.

**Theorem (Matoušek, 1992, Theorems 3.1, 4.1, and 5.1; Agarwal, 2016, Theorem 3.2).** Let $P \subset \mathbb{R}^d$ be a set of $n \ge 4$ points in fixed dimension $d \ge 2$, and let $r$ be an integer satisfying $1 < r \le n / 2$.

1. (**Partition Theorem**) There exists a *simplicial partition* $\Pi = \{(P_1, \Delta_1), \dots, (P_m, \Delta_m)\}$ partitioning $P = P_1 \sqcup \cdots \sqcup P_m$ with $P_i \subset \Delta_i$ (each $\Delta_i$ a relatively open simplex in $\mathbb{R}^d$) such that $n/r \le |P_i| \le 2n/r$ for every $i$ (so every part size is an integer in $[\lceil n/r \rceil, \lfloor 2n/r \rfloor]$), and every hyperplane $h \subset \mathbb{R}^d$ crosses at most $O\!\left(r^{1 - 1/d}\right)$ simplices $\Delta_i$.
2. (**Simplex Range Searching in the commutative semigroup model**) For weights in an arbitrary commutative semigroup (in particular, simplex range counting), recursive partition trees using $O(n)$ space achieve: (a) with constant branching parameter $r$, $O(n \log n)$ preprocessing time and $O\!\left(n^{1 - 1/d + \varepsilon}\right)$ query time for any fixed $\varepsilon > 0$; and (b) with a non-constant branching parameter $r$ growing with subproblem size (e.g., $r = n^\delta$ or polylogarithmic in $n$), $O\!\left(n^{1 - 1/d} (\log n)^{O(1)}\right)$ query time.

## Depends on

- [Relatively open simplex in $\mathbb{R}^d$](../../../Geometry/convex-geometry/combinatorial-convexity/relatively-open-simplex.md)
- [Simplicial partition and hyperplane crossing number](simplicial-partition-and-crossing-number.md)

## Proof depends on

- [ε-net theorem](../../computational-geometry/epsilon-nets-and-epsilon-samples/epsilon-net-theorem.md)

## Expansion

Add a planned proof-prerequisite page for Chazelle–Friedman $(1/t)$-cuttings (a decomposition of $\mathbb{R}^d$ into $O(t^d)$ simplices each crossed by at most $|H|/t$ hyperplanes from a test set $H$, built using [the $\varepsilon$-net theorem](../../computational-geometry/epsilon-nets-and-epsilon-samples/epsilon-net-theorem.md)). Prove the Matoušek test-set lemma (a set $Q$ of $O(r^d)$ test hyperplanes controls the maximum crossing number over all hyperplanes in $\mathbb{R}^d$ up to a constant factor), greedily extract cells $(P_i, \Delta_i)$ of integer size $\lceil n/r \rceil$ via multiplicative reweighting on $Q$ (each step choosing a simplex of a $(1/t)$-cutting of the reweighted arrangement) until fewer than $2\lceil n/r \rceil$ points remain, folding the final remainder into the last cell (or distributing at most $\lceil n/r \rceil - 1$ points across cells) so every part size lies in $[n/r, 2n/r]$ for integer $1 < r \le n/2$; then analyze both the constant-$r$ partition tree ($O(n^{1 - 1/d + \varepsilon})$ queries, $O(n \log n)$ preprocessing) and the growing-$r$ partition tree ($O(n^{1 - 1/d}(\log n)^{O(1)})$ queries) in the commutative semigroup model.

## Sources

- J. Matoušek, "Efficient partition trees", *Discrete & Computational Geometry* 8(3) (1992), 315–334 Theorems 3.1, 4.1, and 5.1 (conference version: *SoCG 1991*, 1–9).
- P. K. Agarwal, "Simplex range searching and its variants: a review", in *A Journey Through Discrete Mathematics*, Springer, 2017, Theorem 3.2.
