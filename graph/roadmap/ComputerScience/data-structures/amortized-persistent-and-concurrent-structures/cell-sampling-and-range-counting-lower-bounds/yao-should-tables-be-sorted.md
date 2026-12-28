# Yao's theorem: optimal cell-probe complexity of static membership (Should Tables Be Sorted?)

Storing a set of $n$ keys from a sufficiently large universe in $n$ table cells cannot beat binary search: any deterministic scheme storing a permutation of the $n$ keys requires $\lceil \log_2(n + 1) \rceil$ cell probes in the worst case.

**Theorem (Yao, 1981).** Consider the static dictionary (membership) problem in the cell-probe model: store an $n$-element subset $S \subseteq \{1, \dots, U\}$ as a table $T[1..n]$ whose $n$ cells hold a permutation of the $n$ keys in $S$, so that membership queries "$x \in S$?" are answered by adaptively probing cells of $T$. There exists a threshold $U_0(n)$ such that whenever $U \ge U_0(n)$, every deterministic storage and query strategy requires worst-case query time at least

$$
\lceil \log_2(n + 1) \rceil
$$

cell probes, matching binary search on a sorted array.

## Depends on

- [Static cell-probe structure with space $S$ and query time $t$](static-cell-probe-structure.md)

## Proof depends on

- [Infinite Ramsey theorem](../../../../Combinatorics/ramsey-theory/structural-ramsey/infinite-ramsey-theorem.md)

## Expansion

Formalize deterministic decision trees probing a table $T[1..n]$ storing a permutation of $S \in \binom{[U]}{n}$. Prove Yao's hypergraph Ramsey and adversary argument (Yao, 1981, Lemma 1 and Theorem 1; STAN-CS-79-753): (1) color each $n$-subset $S \in \binom{[U]}{n}$ by the relative-order permutation $\pi \in S_n$ in which the storage scheme places the sorted elements of $S$ into $T[1..n]$; by the finite Ramsey theorem for $n$-uniform hypergraphs (derived from [the infinite Ramsey theorem](../../../../Combinatorics/ramsey-theory/structural-ramsey/infinite-ramsey-theorem.md) by compactness, or proved directly with an explicit $U_0(n)$), for $U \ge U_0(n)$ there exists a large monochromatic subset $W \subseteq [U]$ on which every $n$-subset $S \subseteq W$ is stored in one fixed permutation $\pi$ (so reordering cell indices makes every table on $W$ sorted; Lemma 1); and (2) against *any* deterministic adaptive query strategy on $W$ (for both member and nonmember queries), run Yao's adversary maintaining a consistent interval of remaining valid tables $S \subseteq W$ to force at least $\lceil \log_2(n + 1) \rceil$ cell probes (Theorem 1).

## Sources

- A. C.-C. Yao, "Should tables be sorted?", *Journal of the ACM* 28(3) (1981), 615–628, Lemma 1 and Theorem 1 (conference version: *FOCS 1978*, 22–27).
