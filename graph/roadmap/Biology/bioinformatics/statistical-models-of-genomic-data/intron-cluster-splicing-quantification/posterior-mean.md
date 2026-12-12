# Posterior mean of the shared proportions

For `λ`, `a`, `b` and an isoform `j`,

$$\mathbb E(\alpha_j \mid R, \lambda, a, b) = \frac{\sum_{Z, E} \int \alpha_j\,
P(R, Z, E \mid \theta)\, d\pi(\theta)}{\sum_{Z, E} \int P(R, Z, E \mid \theta)\, d\pi(\theta)},$$

with `π = paramPrior λ a b`, `P(R, Z, E | θ) = ReadData.jointWeight Z E θ` and `α_j` read
through `ENNReal.ofReal` (`ae_paramPrior`: `α_j > 0` for `π`-almost every `θ` when every
`λ_j > 0`, `a > 0` and `b > 0`).

## Sources

- W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017), <https://doi.org/10.48550/arXiv.1603.05915>, Section 2.6, Lemma 2.1, the posterior mean `E(α | R, λ, a, b)`.
