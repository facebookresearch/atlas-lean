# Gram form of the latent-factor Poisson edge weights

Let `V` be a finite set of genes,
`U : Matrix (Fin r) V ℝ` the latent factors (column `u_s` for gene `s`) and
`W : Matrix (Fin r) (Fin r) ℝ`. The matrix `Θ` of edge weights `θ_st = u_sᵀ Wᵀ W u_t`
(`edgeWeights`, all `s, t` included) equals `(W U)ᵀ (W U)`; it is symmetric (`θ_st = θ_ts`),
positive semidefinite, and of rank at most `r`.

## Sources

- M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions", *Bioinformatics* 31(12) (2015), i230–i239, Section 3.3 (the symmetry of the pairwise weights of Eq. (6)).
