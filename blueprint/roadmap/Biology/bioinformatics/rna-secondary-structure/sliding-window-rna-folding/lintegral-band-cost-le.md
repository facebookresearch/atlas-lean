# Expected running time `O(N L)`

**Expected running time `O(N L)`** (Theorem 3 of the source, time part), under the
polymer-folding assumption: if `0 ≤ b` and, for a random table `V ω` of closed-structure
energies, the optimal folding of `sᵢ ⋯ sⱼ` is closed (`IsClosedOptimal`) with probability at most
`b (j - i)^{-c}` for all `i < j`, then the expected operation count of the band algorithm on a
sequence of length `N` with windows of length `L` is at most `N L (2 + ψ(L))`. Each entry costs
one comparison, the candidate `k = i` (at most one), and the expected number of candidates
`k ∈ (i, j)`, at most `ψ(L)`. No measurability of `V` is assumed: the probabilities are outer
measures.

## Sources

- Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster engine for consecutive windows folding and its application to the analysis of genomic folding asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "Review: RNA folding in O(N²) expected time" (polymer-folding model, ψ) and Theorem 3 with its proof.
