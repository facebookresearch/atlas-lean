# Matoušek's simplicial partition theorem for range searching

Every finite point set in $\mathbb{R}^d$ admits a balanced simplicial partition with optimal hyperplane crossing number $O(r^{1 - 1/d})$, yielding near-optimal linear-space simplex range searching data structures.

**Theorem (Matoušek, 1992).** Let $P \subset \mathbb{R}^d$ be a set of $n$ points in fixed dimension $d \ge 2$, and let $1 < r \le n$ be a parameter.

1. (**Partition Theorem**) There exists a *simplicial partition* $\Pi = \{(P_1, \Delta_1), \dots, (P_m, \Delta_m)\}$ partitioning $P = P_1 \sqcup \cdots \sqcup P_m$ with $P_i \subset \Delta_i$ (each $\Delta_i$ a relatively open simplex in $\mathbb{R}^d$) such that $n/r \le |P_i| \le 2n/r$ for every $i$, and every hyperplane $h \subset \mathbb{R}^d$ crosses at most $O\!\left(r^{1 - 1/d}\right)$ simplices $\Delta_i$.
2. (**Simplex Range Searching**) Recursively building a partition tree yields a linear-space ($O(n)$) data structure answering any simplex range counting or semigroup query in time $O\!\left(n^{1 - 1/d} (\log n)^{O(1)}\right)$ (and with $O(n \log n)$ preprocessing time for constant $r$).

## Depends on

- [ε-net theorem](epsilon-net-theorem.md)

## Proof depends on

- [ε-net theorem](epsilon-net-theorem.md)

## Expansion

Formalize finite test sets of hyperplanes $Q$, crossing numbers $\kappa(\Pi, h)$, and $(1/t)$-cuttings of hyperplane arrangements (Chazelle–Friedman / Matoušek: an arrangement of $m$ hyperplanes in $\mathbb{R}^d$ can be triangulated into $O(t^d)$ simplices each crossed by at most $m / t$ hyperplanes). Prove Matoušek's multiplicative-weights / test-set construction: (1) construct a test set $Q$ of $O(r^d)$ hyperplanes such that any simplicial partition with crossing number $O(r^{1-1/d})$ on $Q$ has crossing number $O(r^{1-1/d})$ on all hyperplanes; (2) iteratively extract each piece $(P_i, \Delta_i)$ of size $n/r$ via a $(1/t)$-cutting of the weighted test set $Q$, doubling weights of crossed hyperplanes at each step; and (3) analyze the exponential potential function to bound the maximum crossing number over $Q$ by $O(r^{1 - 1/d})$.

## Sources

- J. Matoušek, "Efficient partition trees", *Discrete & Computational Geometry* 8(3) (1992), 315–334 (conference version: *SoCG 1991*, 1–9).
