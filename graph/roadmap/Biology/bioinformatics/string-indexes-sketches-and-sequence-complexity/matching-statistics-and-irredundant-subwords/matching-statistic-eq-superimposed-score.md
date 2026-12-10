# Proposition 1: matching statistics from the irredundant common subwords

At every position
`i`, the matching statistic `l_{s₁}(i)` of `s₁` against `s₂` equals the largest score
`|w| - (i - k)` over the irredundant common subwords `w` of `s₁` and `s₂` and the positions `k` of
their occurrences in `s₁` with `k ≤ i < k + |w|`, and `0` when there is no such pair.

## Sources

- M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying subwords", Algorithms for Molecular Biology 7 (2012) 34, Methods, Proposition 1 and its proof.
