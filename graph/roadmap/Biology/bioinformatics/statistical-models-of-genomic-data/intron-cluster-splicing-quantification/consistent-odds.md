# Odds of a consistency indicator

For `λ`, origins `Z`, indicators `E`, a sample `d` and
`γ`,

$$\frac{\gamma}{1 - \gamma} \cdot \frac{M(n^{E, d \mapsto 1})}
{M(n^{E, d \mapsto 0})\, M(n^{(d)})},$$

where `M = dirichletMarginal λ` is the Dirichlet–multinomial marginal likelihood
`M(k) = B(λ + k) / B(λ)`, `n^{E, d ↦ b}` are the pooled counts of the consistent samples when
`E d` is set to `b`, and `n^{(d)}` are the counts of sample `d` alone.

## Sources

- W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017), <https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, (2.3), the odds of `E_d` as the ratio of the joint probabilities with `E_d = 1` and `E_d = 0`. This formula corrects the closed form printed in (2.3), which uses the Gamma-function quotients `B_1` and `B_0^{(d)}` in place of `M` and so drops the normalizations `1 / B(λ)`; they do not cancel, because the number of samples outside the consistent group changes with `E_d`.
