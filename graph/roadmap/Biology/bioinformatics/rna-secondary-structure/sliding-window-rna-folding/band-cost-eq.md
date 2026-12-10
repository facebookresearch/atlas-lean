# Operation count of the algorithm

The band costs one comparison per entry plus one
evaluation per candidate already in the row's list, that is
`∑_{i < N} ∑_{a < min L (N - i)} (1 + #{k ∈ [i, i + a) | V(i, k) < splitMin V i k})`.

## Sources

- Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster engine for consecutive windows folding and its application to the analysis of genomic folding asymmetry", BMC Bioinformatics 10 (2009), 76, Results, proof of Theorem 3.
