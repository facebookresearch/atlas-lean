# Main folding recursion

**Main folding recursion** (Eq. (1) of the source): for a table `V` of closed-structure
energies, `V i j` the least energy of a structure on `sᵢ ⋯ sⱼ` in which `i` pairs with `j`
(`⊤` if there is none), `mfe V i j` is
`W(i, j) = min (V(i, j), min_{i ≤ k < j} W(i, k) + W(k + 1, j))`.
Positions are `0`-based; for `j < i` the inner minimum is empty and `mfe V i j = V i j`.

## Sources

- Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster engine for consecutive windows folding and its application to the analysis of genomic folding asymmetry", BMC Bioinformatics 10 (2009), 76, Results, "The fast sliding algorithm", Eq. (1).
