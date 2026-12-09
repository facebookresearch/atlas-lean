# Joint density of the reads and the latent variables

For origins `Z`, indicators `E` and
parameters `θ = ((α, β), γ)`,

$$\prod_{d,i} h^{(d)}_{i, Z^{(d)}_i}\, \tau^{(d)}_{Z^{(d)}_i} \cdot P(E \mid \gamma),
\qquad \tau = \text{`proportions E α β`},$$

in `[0, ∞]`: the product of `h` is read through `ENNReal.ofReal`, each factor `τ` through
`ENNReal.ofReal` as in `seqLikelihood`, and `P(E | γ)` through `ENNReal.ofReal`.

## Sources

- W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017), <https://doi.org/10.48550/arXiv.1603.05915>, Section 2.4, the factors `P(R, Z | τ, E)` and `P(E | γ)` of the joint probability.
