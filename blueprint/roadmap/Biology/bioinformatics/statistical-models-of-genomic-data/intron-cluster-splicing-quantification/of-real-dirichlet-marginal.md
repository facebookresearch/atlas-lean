# The marginal likelihood is a prior predictive probability

If `λ_j > 0` for every `j`,
then for every sequence `s` of `N` labels with counts `n(s)`,

$$\frac{B(\lambda + n(s))}{B(\lambda)} = P(s),$$

where the left side is `dirichletMarginal λ n(s)` and `P(s)` is the probability of `s` when the
label probabilities are drawn from `Dir(λ)` and the `N` labels are then drawn independently from
them (`categoricalSeqKernel n N ∘ₘ dirichletMeasure λ`).

## Sources

- W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017), <https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, the Dirichlet integral used to integrate out `τ`.
