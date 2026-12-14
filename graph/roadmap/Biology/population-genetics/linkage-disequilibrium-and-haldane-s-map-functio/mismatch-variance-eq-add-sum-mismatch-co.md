# Covariance decomposition of the mismatch variance in the index of association

For a
sample `x : Fin n → Fin l → α` of `n` haploid isolates typed at `l` loci, let `D_j` be the
indicator that the two isolates of an unordered pair of distinct isolates carry different alleles
at locus `j`, `D` the number of loci at which they differ, and `h_j` the unbiased gene diversity
at locus `j`. Over the `M = n.choose 2` pairs, with divisor `M`, let `V_D` be the variance of `D`
and `Cov(D_j, D_k)` the covariance of `D_j` and `D_k`. Then

`V_D = V_e + ∑_j ∑_{k ≠ j} Cov(D_j, D_k)`, with `V_e = ∑_j h_j * (1 - h_j)`,

and each `Cov(D_j, D_k)` is the fraction of the pairs that differ at both `j` and `k` minus
`h_j * h_k`. So `V_D = V_e` when `Cov(D_j, D_k) = 0` for all `j ≠ k`; for `j ≠ k` and `n ≥ 2`,
`Cov(D_j, D_k) = 0` says that, for a pair drawn uniformly at random, the events of differing at
`j` and at `k` are independent. LIAN compares `V_D` with `V_e`, the variance expected for linkage
equilibrium (Haubold and Hudson 2000; LIAN 3.7 documentation, §1).
