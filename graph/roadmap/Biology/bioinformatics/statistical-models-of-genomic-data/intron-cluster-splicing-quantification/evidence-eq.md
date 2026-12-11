# Evidence in closed form

If `λ_j > 0` for every `j`, `h_{i,j}^{(d)} ≥ 0` for all `d`, `i`,
`j`, `a > 0` and `b > 0`, then

$$P(R, Z, E \mid \lambda, a, b) = \text{`collapsedLik λ Z E`} \cdot
\frac{B(a + \sum_d E_d,\ b + D - \sum_d E_d)}{B(a, b)}.$$

## Sources

- W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017), <https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, the display that integrates out `τ`, and Section 2.3, `γ ∼ Beta(a, b)`.
