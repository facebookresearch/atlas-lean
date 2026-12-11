# Fixed number of sparse EM updates for the iCluster model

For a stacked data matrix
`X` with `n` columns, a lasso threshold `λ ≥ 0` and initial parameters (a platform for each
feature row, loadings `W` and noise variances `ψᵢ > 0`), round `0` returns the initial
parameters and round `r + 1` applies one sparse EM update to the parameters after round `r`.
One update forms the posterior mean `M = AX` of the scores, with `A = Wᵀ(WWᵀ + diag(ψ))⁻¹`,
and the expected scatter `S = n(I − AW) + MMᵀ`; it takes the diagonal entries of
`(XXᵀ − WMXᵀ)/n` as the new variances, replaces each entry `b` of `XMᵀS⁻¹` by
`sign(b) max(|b| − λ, 0)` and rescales each resulting column to unit Euclidean norm. An update
is undefined for empty data, a singular `S`, a nonpositive new variance or a zero thresholded
column, and every later round is then undefined too. The source iterates until convergence;
here the number of rounds is an argument, and neither convergence nor maximization of the EM
objective is asserted.

## Sources

- R. Shen, A. B. Olshen and M. Ladanyi, Bioinformatics 25 (2009), §2.4, <https://doi.org/10.1093/bioinformatics/btp543>.
