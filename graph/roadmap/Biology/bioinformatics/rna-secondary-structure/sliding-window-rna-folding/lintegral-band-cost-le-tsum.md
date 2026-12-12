# Expected running time `O(N L)` with a constant independent of `N` and `L`

If `0 ≤ b`,
`1 < c` and the polymer-folding bound `μ {ω | IsClosedOptimal (V ω) i j} ≤ b (j - i)^{-c}` holds
for all `i < j`, then the expected operation count of the band algorithm is at most
`N L (2 + b ∑_{q ≥ 1} q^{-c})`.

## Sources

- Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster engine for consecutive windows folding and its application to the analysis of genomic folding asymmetry", BMC Bioinformatics 10 (2009), 76, Results, Theorem 3.
