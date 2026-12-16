# The joint density at nonnegative proportions

If `h_{i,j}^{(d)} ≥ 0` for all `d`, `i`,
`j`, and the proportions `τ = proportions E α β` of `θ = ((α, β), γ)` are nonnegative, then
`ReadData.jointWeight Z E θ` is `ENNReal.ofReal` of
`ReadData.completeLik τ Z * consistencyPrior E γ`.

## Sources

- W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017), <https://doi.org/10.48550/arXiv.1603.05915>, Section 2.4, the factors `P(R, Z | τ, E)` and `P(E | γ)`.
