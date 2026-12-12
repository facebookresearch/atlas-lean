# Yao's theorem (Should Tables Be Sorted?): Ω(log n) cell-probe lower bound for n-cell dictionaries

Over a sufficiently large key universe, no static membership data structure storing $n$ keys in $n$ key-sized memory cells can beat binary search on a sorted array, establishing the founding theorem of the cell-probe model.

**Theorem (Yao, 1981).** Consider the static dictionary (membership) problem for subsets $S \subseteq [U]$ of size $|S| = n$ in the cell-probe model, where the table consists of $n$ cells each storing a single element of $[U]$ (or a blank) and a query for $x \in [U]$ adaptively probes table cells to decide whether $x \in S$. There exists a threshold universe size $U_0(n)$ (explicitly bounded via Ramsey theory) such that for all $U \ge U_0(n)$, every deterministic $n$-cell storage scheme and query algorithm has worst-case query cost at least

$$
\lceil \log_2(n + 1) \rceil
$$

cell probes. In contrast, for $U$ small enough (or with one extra cell / larger alphabet), $O(1)$ probes are achievable.

## Depends on

- [Static cell-probe structure with space $S$ and query time $t$](static-cell-probe-structure.md)

## Proof depends on

- [Static cell-probe structure with space $S$ and query time $t$](static-cell-probe-structure.md)

## Expansion

Formalize Yao's $n$-cell key-storage model (an encoding map assigning each $n$-subset $S \in \binom{[U]}{n}$ a permutation / placement of $S$ into $n$ cells, together with an adaptive decision-tree query algorithm reading cell contents). Apply hypergraph Ramsey's theorem to extract a large homogeneous sub-universe $U' \subseteq [U]$ on which the cell-placement permutation depends only on the relative order of the $n$ keys and every query comparison depends only on relative order against the probed cell values. Reduce any $t$-probe query tree on $U'$ to a comparison-based membership search over $n$ sorted items, proving $2^t - 1 \ge n$, i.e., $t \ge \lceil \log_2(n + 1) \rceil$.

## Sources

- A. C.-C. Yao, "Should tables be sorted?", *Journal of the ACM* 28(3) (1981), 615–628 (conference version: *FOCS 1978*, 22–27).
