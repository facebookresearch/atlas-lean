# One draw's proportions are a conditional posterior mean

If `λ_j > 0` for every `j`,
`h_{i,j}^{(d)} ≥ 0` for all `d`, `i`, `j`, `a > 0` and `b > 0`, then for origins `Z`,
indicators `E` and an isoform `j`,

$$\int \alpha_j\, P(R, Z, E \mid \theta)\, d\pi(\theta) = \alpha^{(Z, E)}_j \cdot
P(R, Z, E \mid \lambda, a, b),$$

with `π = paramPrior λ a b`, `α_j` read through `ENNReal.ofReal` and
`α^{(Z, E)} = ReadData.consistentDraw λ Z E`: the posterior mean of `α_j` given `Z` and `E` is
`α^{(Z, E)}_j` whenever the evidence of `Z` and `E` is positive.

## Sources

- W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017), <https://doi.org/10.48550/arXiv.1603.05915>, the supplementary information of the arXiv source, "Proof of Lemma 2.1" (`E(α_j | Z, E, R, λ, a, b) = g_j(X)`) and Section 2.6, (2.6).
