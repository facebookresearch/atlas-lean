# Average-linear-time sparse distance computation for typing profiles

Let $P$ be a set of $d$ allelic typing profiles (for instance MLST or cgMLST allele vectors) of length $m$ over an integer alphabet $\Sigma$, $|\Sigma| = \sigma > 1$, and $0 < k < m$ a maximum Hamming distance. Distance-based phylogenetic methods such as goeBURST need only the pairs at distance at most $k$: goeBURST computes a minimum spanning forest of the graph $G = (P, \{(u,v) : H(u,v) \le k\})$ with lexicographic tie-breaking by locus-variant counts, a graphic-matroid greedy problem. Computing all pairwise distances costs $\Theta(md^2)$.

**Algorithm.** Concatenate the profiles into a string $s$ of length $md$, build its suffix array, LCP array and a constant-time range-minimum structure over LCP ($O(md)$ time and space). Split each profile into $k+1$ non-overlapping aligned blocks of length $L = \lfloor m/(k+1) \rfloor$; by the pigeonhole principle, two profiles at Hamming distance at most $k$ share at least one identical aligned block. Group suffixes starting at the same block index whose longest common prefix is at least $L$ (LCP clusters), and verify each candidate pair in $O(k)$ time with range-minimum queries on LCP that jump from mismatch to mismatch.

**Theorem 1.** If the profile letters are i.i.d. uniform over $\Sigma$, the algorithm reports all pairs at Hamming distance at most $k$ in $O(md)$ average-case time and space provided

$$(k+1)\log(md) \le (m - k - 1)\log\sigma .$$

(The source prints this condition as $k < (m-k-1)\log\sigma/\log(md)$; its proof bounds the expected time by $O\big(md + (md)^{2 - (m-k-1)\log\sigma / ((k+1)\log(md))}\big)$, which is $O(md)$ when the exponent is at most $1$, that is, under the condition displayed above.)

**Theorem 2.** Under the same model, with the profiles indexed by a suffix tree, all profiles within distance $k$ of a query profile are found in $O(m)$ average-case time under the same condition on $k$ (worst case $O(md + m\log md)$). (The source prints this condition too as $k < (m-k-1)\log\sigma/\log(md)$; its proof bounds the expected time by $O\big(m + m\,(md)^{1 - (m-k-1)\log\sigma / ((k+1)\log(md))}\big)$, which is $O(m)$ under the condition displayed in Theorem 1.)

## Depends on

- [Kruskal's algorithm gives a minimum spanning forest](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/kruskal-s-algorithm/kruskal-minimal.md)
- [The LCP array](../../../../ComputerScience/data-structures/tries-and-integer-dictionaries/suffix-array/lcp-array.md)

## Proof depends on

- [Suffix array](../../../../ComputerScience/data-structures/tries-and-integer-dictionaries/suffix-array/suffix-array.md)
- [Sparse table range-minimum query](../../../../ComputerScience/data-structures/range-query-and-spatial-structures/sparse-table/query.md)

## Expansion

The expected number of spurious candidate pairs is at most $B d/\sigma^{L}$, where $B = d\lfloor m/L\rfloor$ is the number of blocks, since two random aligned blocks agree with probability $\sigma^{-L}$. Each costs $O(k)$ to verify, giving $O\big(md + (md)^{2 - (m-k-1)\log\sigma / ((k+1)\log(md))}\big)$, which is $O(md)$ when the exponent is at most $1$, that is, under the condition $(k+1)\log(md) \le (m-k-1)\log\sigma$ of Theorem 1; under the source's printed condition $k < (m-k-1)\log\sigma/\log(md)$ the exponent can exceed $1$. In the source's experiments (Table 3) the LCP-cluster method computes the pairs within distance $k$ up to two orders of magnitude faster than the naive method in most cases. The goeBURST integration instead uses the suffix-array binary-search variant (the LCP-cluster approach was not incorporated because its running time "did not improve much"), which on the C. jejuni dataset at $k = 52$ takes about 36 s against about 115 s for the naive approach, a threefold speedup.

## Sources

- J. A. Carriço, M. Crochemore, A. P. Francisco, S. P. Pissis, B. Ribeiro-Gonçalves and C. Vaz, "Fast phylogenetic inference from typing data", Algorithms for Molecular Biology 13 (2018), Algorithms 1–2 and Theorems 1–2, <https://doi.org/10.1186/s13015-017-0119-7>, PMCID: PMC5815242.
