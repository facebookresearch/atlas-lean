# Matoušek's partition theorem: simplicial partitions and near-optimal halfspace range searching

Every finite point set in $\mathbb{R}^d$ admits a balanced simplicial partition with hyperplane crossing number $O(r^{1 - 1/d})$, yielding linear-space simplex range searching data structures with query time $O(n^{1 - 1/d} (\log n)^{O(1)})$.

**Theorem (Matoušek, 1992).** Let $P \subset \mathbb{R}^d$ be a set of $n$ points in fixed dimension $d \ge 2$, and let $1 < r \le n$ be a parameter.

1. (**Partition Theorem**) There exists a *simplicial partition* $\Pi = \{(P_1, \Delta_1), \dots, (P_m, \Delta_m)\}$ partitioning $P = P_1 \sqcup \cdots \sqcup P_m$ with $P_i \subset \Delta_i$ (each $\Delta_i$ a relatively open simplex in $\mathbb{R}^d$) such that $n/r \le |P_i| \le 2n/r$ for every $i$, and every hyperplane $h \subset \mathbb{R}^d$ crosses at most $O\!\left(r^{1 - 1/d}\right)$ simplices $\Delta_i$.
2. (**Simplex Range Searching**) Recursively building a partition tree yields a linear-space ($O(n)$) data structure answering any simplex range counting or semigroup query in time $O\!\left(n^{1 - 1/d} (\log n)^{O(1)}\right)$ (with $O(n \log n)$ preprocessing time for constant $r$).

## Depends on

- [Relatively open simplex in $\mathbb{R}^d$](relatively-open-simplex.md)
- [Simplicial partition and hyperplane crossing number](simplicial-partition-and-crossing-number.md)

## Proof depends on

- [ε-net theorem](../../computational-geometry/epsilon-nets-and-epsilon-samples/epsilon-net-theorem.md)

## Expansion

Add a planned proof-prerequisite page for Chazelle–Friedman $(1/t)$-cuttings (a decomposition of $\mathbb{R}^d$ into $O(t^d)$ simplices each crossed by at most $|H|/t$ hyperplanes from a test set $H$, built using [the $\varepsilon$-net theorem](../../machine-learning/pac-learning/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/epsilon-net-theorem.md)). Prove the Matoušek test-set lemma (a set $Q$ of $O(r^d)$ test hyperplanes controls the maximum crossing number over all hyperplanes in $\mathbb{R}^d$ up to a constant factor), greedily extract cells $(P_i, \Delta_i)$ of size $n/r$ via multiplicative reweighting on $Q$ (each step choosing a simplex of a $(1/t)$-cutting of the reweighted arrangement), and analyze the resulting recursive partition tree for linear-space simplex range searching.

## Sources

- J. Matoušek, "Efficient partition trees", *Discrete & Computational Geometry* 8(3) (1992), 315–334 (conference version: *SoCG 1991*, 1–9).
