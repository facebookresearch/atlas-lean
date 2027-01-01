# Sparse Hamming distances in average linear time

This page is about computing, for a set of allelic typing profiles, only the pairs of profiles whose Hamming distance is at most a threshold $k$. Distance-based phylogenetic methods such as goeBURST need only these pairs. The page gives the average-case time and space of a suffix-array algorithm for this task when the profile letters are random.

Let $P$ be a set of $d$ allelic typing profiles (for instance MLST or cgMLST allele vectors) of length $m$ over an integer alphabet $\Sigma$, $|\Sigma| = \sigma > 1$, and $0 < k < m$ a maximum Hamming distance. For $u, v \in P$, $H(u,v)$ is the Hamming distance between $u$ and $v$, that is, the number of positions at which they differ. Computing all pairwise distances costs $\Theta(md^2)$. Here $\log$ is the logarithm to any fixed base, the same base on both sides of the condition below.

**Algorithm.** Concatenate the profiles into a string $s$ of length $md$. Build its suffix array, which lists the suffixes of $s$ in lexicographic order. Build its LCP array, which gives the length of the longest common prefix of each two consecutive suffixes in that order. Build a constant-time range-minimum structure over LCP, which returns the position of a smallest LCP entry in any index range. These take $O(md)$ time and space. Split each profile into $k+1$ non-overlapping aligned blocks of length $L = \lfloor m/(k+1) \rfloor$. By the pigeonhole principle, two profiles at Hamming distance at most $k$ share at least one identical aligned block. Group suffixes that start at the same block index and whose longest common prefix is at least $L$ (LCP clusters). Verify each candidate pair in $O(k)$ time with range-minimum queries on LCP that jump from mismatch to mismatch.

**Theorem.** If the profile letters are i.i.d. uniform over $\Sigma$, the algorithm reports all pairs at Hamming distance at most $k$ in $O(md)$ average-case time and space provided

$$(k+1)\log(md) \le (m - k - 1)\log\sigma .$$

(The source prints this condition as $k < (m-k-1)\log\sigma/\log(md)$. Its proof bounds the expected time by $O\big(md + (md)^{2 - (m-k-1)\log\sigma / ((k+1)\log(md))}\big)$, which is $O(md)$ when the exponent is at most $1$, that is, under the condition displayed above.)

## Depends on

- [The LCP array](../../../../ComputerScience/data-structures/tries-and-integer-dictionaries/suffix-array/lcp-array.md)

## Proof depends on

- [Suffix-array construction by the DC3 algorithm](../../../../ComputerScience/data-structures/tries-and-integer-dictionaries/suffix-array/dc3-suffix-array-construction.md)
- [Kasai's algorithm computes the LCP array](../../../../ComputerScience/data-structures/tries-and-integer-dictionaries/suffix-array/kasai-suffix-array.md)
- [Kasai's algorithm has cost at most $4n$](../../../../ComputerScience/data-structures/tries-and-integer-dictionaries/suffix-array/construction-time-of-suffix-arrays-lcp-arrays-and-suffix-trees.md)

## Remarks

**The source's claims beyond the statement above.** The problem is motivated by goeBURST, which needs only the pairs of profiles at Hamming distance at most $k$ (Use case 1: goeBURST algorithm). In most cases the approach based on LCP clusters is the fastest, up to two orders of magnitude compared to the naïve approach (Table 3). The LCP-cluster approach was not incorporated into the goeBURST implementation, as its running time did not improve much; with the suffix-array binary-search variant, on the C. jejuni dataset with $k=52$ the running time is around 36 s while the naïve approach takes around 115 s, a threefold speedup (Results).

## Sources

- J. A. Carriço, M. Crochemore, A. P. Francisco, S. P. Pissis, B. Ribeiro-Gonçalves and C. Vaz, "Fast phylogenetic inference from typing data", Algorithms for Molecular Biology 13 (2018), Algorithm 1, Theorem 1 and its proof (section "Average-case analysis"), <https://doi.org/10.1186/s13015-017-0119-7>, PMCID: PMC5815242.
