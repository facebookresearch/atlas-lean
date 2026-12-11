# Collapsed likelihood

For `λ`, origins `Z` and indicators `E`,

$$\prod_{d,i} h^{(d)}_{i, Z^{(d)}_i} \cdot \frac{B(\lambda + n^{E})}{B(\lambda)}
\cdot \prod_{d : E_d = 0} \frac{B(\lambda + n^{(d)})}{B(\lambda)},$$

where `n^E` are the pooled counts of the consistent samples, `n^{(d)}` the counts of sample `d`,
and each quotient `B(λ + k) / B(λ)` is the Dirichlet–multinomial marginal likelihood
`dirichletMarginal λ k`.

## Sources

- W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017), <https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, the display that integrates out `τ`, with the Dirichlet–multinomial marginal likelihoods in place of the Gamma-function quotients `B_1` and `B_0^{(d)}`.
