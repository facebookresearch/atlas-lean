# Crochemore-Landau-Ziv-Ukelson subquadratic alignment for arbitrary scoring matrices

Global and local alignment of two strings over a fixed alphabet with an arbitrary real scoring matrix and linear gap penalties can be computed in O(n^2 / log n) time, by reusing block computations along Lempel–Ziv phrases.

Let $s,t$ be strings of length $n$ over a fixed finite alphabet $\Sigma$, scored with an arbitrary real substitution matrix and linear gap penalties, as in the source's model; computation is on a real RAM.

**Theorem (Crochemore–Landau–Ziv-Ukelson, 2003).** Under the hypotheses above, the optimal global and local alignment scores of $s$ and $t$ can be computed in time

$$
O\Big(\frac{n^2}{\log n}\Big),
$$

by partitioning the dynamic-programming table along LZ78 phrases, representing each block by a DIST matrix that is reused for repeated phrases, and combining blocks with max-plus products of Monge matrices computed by the SMAWK algorithm. The source refines the bound for compressible strings in terms of the number of LZ78 phrases.

## Depends on

- [LZ78 incremental parsing and phrase-count bound](../../../../InformationTheory/source-coding/lz78-incremental-parsing-and-phrase-count-bound.md)

## Proof depends on

- [LZ78 incremental parsing and phrase-count bound](../../../../InformationTheory/source-coding/lz78-incremental-parsing-and-phrase-count-bound.md)
- [The Wagner-Fischer recurrence for general costs](../../../../ComputerScience/string-algorithms/edit-distance-with-general-costs/wagner-fischer-general-costs.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Alignment DP with linear gaps and block decomposition along LZ78 parsing.
2. Reuse of DIST matrices for repeated phrases and Monge/SMAWK max-plus products.
3. Worst-case O(n^2/log n) running time and its refinement by phrase counts.

## Sources

- [M. Crochemore, G. M. Landau and M. Ziv-Ukelson, *A Subquadratic Sequence Alignment Algorithm for Unrestricted Scoring Matrices*, SIAM Journal on Computing (2003)](https://doi.org/10.1137/s0097539702402007)
