# Consistency of the MSIQ estimator (Lemma 2.1)

Let `λ_j > 0` for every `j`,
`h_{i,j}^{(d)} ≥ 0` for all `d`, `i`, `j`, `a > 0` and `b > 0`, and let `X t = (Z^{(t)}, E^{(t)})`
be draws whose visit frequencies converge: for every `(Z, E)`, the number of `t ∈ {1, …, T}` with
`X t = (Z, E)`, divided by `T`, tends to `P(Z, E | R, λ, a, b)` as `T → ∞`. Then for every
isoform `j`,

$$\lim_{T\to\infty} \hat\alpha^{\mathrm{MSIQ}}_j = \mathbb E(\alpha_j \mid R, \lambda, a, b).$$

The source derives the convergence of the visit frequencies from the ergodic theorem for the
Gibbs chain, which is not proved here.

## Sources

- W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017), <https://doi.org/10.48550/arXiv.1603.05915>, Section 2.6, Lemma 2.1, and the supplementary information of the arXiv source, "Proof of Lemma 2.1".
