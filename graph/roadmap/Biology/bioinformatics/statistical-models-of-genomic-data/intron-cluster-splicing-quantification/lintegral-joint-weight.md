# Integrating out the proportions

If `λ_j > 0` for every `j` and `h_{i,j}^{(d)} ≥ 0` for
all `d`, `i`, `j`, then for origins `Z`, indicators `E` and every real `γ`, the integral of
`ReadData.jointWeight Z E ((α, β), γ)` over `α ∼ Dir(λ)` and independent `β d ∼ Dir(λ)` is
`ENNReal.ofReal (ReadData.collapsedJoint λ Z E γ)`.

## Sources

- W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017), <https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, the Dirichlet integral and the display that integrates out `τ`.
