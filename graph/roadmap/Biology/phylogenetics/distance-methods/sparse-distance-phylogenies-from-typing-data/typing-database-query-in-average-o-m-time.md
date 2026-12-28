# Typing-database query in average O(m) time

This page is about querying a typing database. The database is a set of allelic typing profiles indexed by a suffix tree, and the task is to find all profiles in the set within Hamming distance $k$ of a query profile. The page gives the average-case time of a block-search algorithm for this task when the profile letters are random.

Let $P$ be a set of $d$ allelic typing profiles (for instance MLST or cgMLST allele vectors) of length $m$ over an integer alphabet $\Sigma$, $|\Sigma| = \sigma > 1$, and $0 < k < m$ a maximum Hamming distance. Let $u$ be a query profile of length $m$ over $\Sigma$, not necessarily in $P$. For two profiles $u, v$, $H(u,v)$ is their Hamming distance, that is, the number of positions at which they differ. Here $\log$ is the logarithm to any fixed base, the same base on both sides of the condition below.

Concatenate the profiles of $P$ into a string $s$ of length $md$. Index $s$ by its suffix tree $T(s)$, the compact trie of all suffixes of $s$. $T(s)$ is built in $O(md)$ time and space, and perfect hashing gives access to a child of a node by the first letter of its edge label in $O(1)$ time. Split $u$ into $k+1$ non-overlapping blocks of length $L = \lfloor m/(k+1) \rfloor$. Search each block in $T(s)$ from the root in $O(L)$ time. Each occurrence that starts at the same block position within a profile $v \in P$ makes $v$ a candidate. By the pigeonhole principle, every $v$ with $H(u,v) \le k$ is a candidate. Verify each candidate by letter comparisons in $O(m)$ time, and report the profiles $v$ with $H(u,v) \le k$.

**Theorem.** Suppose the letters of the profiles in $P$ and of $u$ are i.i.d. uniform over $\Sigma$, and $k$ satisfies $(k+1)\log(md) \le (m-k-1)\log\sigma$. Then Algorithm 2 reports all $v \in P$ with $H(u,v) \le k$ in $O(m)$ average-case time (worst case $O(md + m\log md)$).

(The source prints this condition as $k < (m-k-1)\log\sigma/\log(md)$. Its proof bounds the expected time by $O\big(m + m\,(md)^{1 - (m-k-1)\log\sigma / ((k+1)\log(md))}\big)$, which is $O(m)$ under the condition stated in the theorem.)

## Depends on

- [Suffix trees in linear time through suffix arrays](../../../../ComputerScience/data-structures/tries-and-integer-dictionaries/suffix-tree/linear-time-suffix-tree-construction.md)
- [Two-level perfect hashing uses linear expected space](../../../../ComputerScience/data-structures/hashing/hashing-analysis/two-level-perfect-hashing-uses-linear-expected-space.md)

## Proof depends on

- [Suffix trees in linear time through suffix arrays](../../../../ComputerScience/data-structures/tries-and-integer-dictionaries/suffix-tree/linear-time-suffix-tree-construction.md)
- [Two-level perfect hashing uses linear expected space](../../../../ComputerScience/data-structures/hashing/hashing-analysis/two-level-perfect-hashing-uses-linear-expected-space.md)

## Sources

- J. A. Carriço, M. Crochemore, A. P. Francisco, S. P. Pissis, B. Ribeiro-Gonçalves and C. Vaz, "Fast phylogenetic inference from typing data", Algorithms for Molecular Biology 13 (2018), Algorithm 2, Theorem 2 and its proof (section "Use case 2: querying typing databases"), <https://doi.org/10.1186/s13015-017-0119-7>, PMCID: PMC5815242.
