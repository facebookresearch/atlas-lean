# Positive expected mismatch variance in the index of association

For a sample
`x : Fin n → Fin l → α` of `n` haploid isolates typed at `l` loci, with
`h_j = n / (n - 1) * (1 - ∑_i p_ij ^ 2)` the unbiased gene diversity at locus `j`, the variance
`V_e = ∑_j h_j * (1 - h_j)` expected under linkage equilibrium is positive exactly when some
locus `j` has `0 < h_j < 1`. These are the `h_j` and `V_e` of LIAN (Haubold and Hudson 2000; LIAN
3.7 documentation, §4.2.1 and the listing of `summaryStatistics.c`).
