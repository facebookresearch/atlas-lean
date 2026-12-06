# Symmetry of the latent-factor Poisson network estimate

Let `V` be a finite set of genes
and `U`, `W` latent factors, with `θ_st = u_sᵀ Wᵀ W u_t`. Then
`θ_st = θ_ts`; `t ∈ N̂(s)` iff `s ∈ N̂(t)` (`neighbourhood`); `(s, t) ∈ Ê` iff `(t, s) ∈ Ê`
(`edgeSet`), and `(s, t) ∈ Ê` iff `s` and `t` are adjacent in `markovGraph Θ`, where
`Θ = (θ_st)` is the matrix of edge weights (`edgeWeights U W`): the graph of the pairs of distinct
genes with `θ_st ≠ 0`. Moreover, for intercepts `θ`, counts `x` and genes
`t ≠ s`, raising `x_t` by one multiplies the Poisson mean `exp(θ_s + ∑_{u ≠ s} θ_su x_u)` of
`X_s` by `exp θ_st`, which equals `exp θ_ts`, the factor by which raising `x_s` multiplies the
mean of `X_t`.

## Sources

- M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions", *Bioinformatics* 31(12) (2015), i230–i239, Section 3.3 (the contribution of `X_t` to `P(X_s | X_{V∖s})` is that of `X_s` to `P(X_t | X_{V∖t})`) and Section 3.4.
