# Posterior mean by the tower property

If `λ_j > 0` for every `j`, `h_{i,j}^{(d)} ≥ 0` for
all `d`, `i`, `j`, `a > 0` and `b > 0`, then for every isoform `j`,

$$\mathbb E(\alpha_j \mid R, \lambda, a, b) = \sum_{Z, E} P(Z, E \mid R, \lambda, a, b)\,
\alpha^{(Z, E)}_j,$$

with `α^{(Z, E)} = ReadData.consistentDraw λ Z E`.

## Sources

- W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017), <https://doi.org/10.48550/arXiv.1603.05915>, the supplementary information of the arXiv source, "Proof of Lemma 2.1" (`E_π[g_j(X)] = E(α_j | R, λ, a, b)`).
