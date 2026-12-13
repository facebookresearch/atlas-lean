# Log dependence ratio versus mutual information

For positive
Dirichlet parameters `λ` and `λ'` over a nonempty alphabet `A` there is a constant `K` such that
for all alignment columns `x y : Fin N → Option A` with `n ≥ 2` gap-free sequences,
`|log R - n I| ≤ K log n`, where `R` is the dependence ratio and `I` the empirical mutual
information. `K` depends only on `λ`, `λ'` and the alphabet, not on the alignment.

## Sources

- L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633, <https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model", equation (5), `R_ij ≈ e^{n I_ij}` for large `n`.
