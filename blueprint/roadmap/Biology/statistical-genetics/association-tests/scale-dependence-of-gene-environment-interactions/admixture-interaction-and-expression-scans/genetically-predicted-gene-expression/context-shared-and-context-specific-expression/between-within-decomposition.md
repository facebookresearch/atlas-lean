# Between within decomposition

Fix a gene measured on a complete finite nonempty individual-by-context array. Each
context is centered and scaled over individuals. Then the expression has zero grand mean, and
the context mean and its residual decompose expression, have zero individual residual sums, are
orthogonal as arrays, and split the total sum of squares into between- and within-individual
contributions.

For the generative model `geneticExpression`, with each individual's noise vector independent
of their genotype vector, the shared genetic effect is `β + meanEffect γ`, and the specific
effect is `γ c - meanEffect γ`; the noise is respectively its context mean and its residual.
Shifting `β` by any vector and every `γ c` by its negative preserves the model and these
deviations, so the context-specific label identifies deviations rather than an absolute
allocation between shared and context effects. This does not assert statistical identification
of effect coordinates without assumptions on the genotype design.

For exchangeable within-individual noise with common positive finite variance `σ2` and
off-diagonal Pearson correlation `ρ` (the covariance of two distinct contexts divided by the
product of their standard deviations), the off-diagonal covariance is `σ2 * ρ` and the specific
noise variance is
`σ2 * (1 - ρ) * (1 - 1 / C)`, a nonincreasing function of `ρ`. Square integrability and a
probability measure make variance finite; positive variance is the domain condition for Pearson
correlation. A single context is allowed and gives zero residual variance. Sample normalization
is imposed on the observed array, while the model identities hold for every realization.

## Sources

- M. Thompson et al., "Multi-context genetic modeling of transcriptional regulation resolves novel disease loci", Nature Communications 13 (2022), 5704, Methods, "An overview of the CONTENT model", Equations (1)–(3), "Decomposing multilevel data", Equations (4)–(5), and "A formal description of CONTENT", https://doi.org/10.1038/s41467-022-33212-0. The source does not print the zero individual residual sums, the sum-of-squares split, the model identities, the shift statement or the specific-noise variance.
