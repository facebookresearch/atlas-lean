# One sparse EM update

For stacked data `X` with `n` columns, current loadings
`W`, positive variances `ψᵢ`, and threshold `λ ≥ 0`, form `A = Wᵀ(WWᵀ + diag(ψ))⁻¹`, `M = AX`, and
`S = n(I − AW) + MMᵀ`. The new variances are the diagonal entries of `(XXᵀ − WMXᵀ)/n`, using the
**current** `W`. Soft-threshold each entry `b` of `B = XMᵀS⁻¹` to `sign(b) max(|b| − λ, 0)`, then
normalize each resulting column to unit Euclidean norm.

Return `none` for empty data, singular `S`, a nonpositive updated variance, or a zero
thresholded column. Singular `S` cannot occur once `0 < n`, since `S` is then positive definite
(`scoreScatter_posDef`). The proposed update is not asserted to maximize the EM objective.

## Sources

- R. Shen, A. B. Olshen and M. Ladanyi, Bioinformatics 25 (2009), §2.4, equations (13)–(14), <https://doi.org/10.1093/bioinformatics/btp543>. The scatter `S` comes from equation (12), which prints `E[Z*Z*ᵀ | X]` with a single covariance term; `S` sums over the `n` independent columns, so it has `n` such terms (`condExp_scatter_given_array`).
