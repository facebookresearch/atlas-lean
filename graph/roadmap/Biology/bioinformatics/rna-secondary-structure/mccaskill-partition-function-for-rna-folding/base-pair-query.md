# Base-pair query

For a sequence $s$ with complementarity relation `pair` and minimum
hairpin size $m$, and for positions $i$ and $j$, the bit query $X_{i,j}$ on the secondary
structures of $s$ asks whether $(i, j)$ is a base pair of the structure: $X_{i,j}(P)$ is `true`
(the answer $1$) when $(i, j) \in P$, and `false` (the answer $0$) otherwise. The source's
version: Li and Reidys define $X_{i,j}$ on the structure ensemble for a base pair $(i, j)$ of
positions of the sequence.

## Sources

- T. J. X. Li and C. M. Reidys, *On an enhancement of RNA probing data using Information Theory*, arXiv:1909.05744 (2019), Section 2.3.
