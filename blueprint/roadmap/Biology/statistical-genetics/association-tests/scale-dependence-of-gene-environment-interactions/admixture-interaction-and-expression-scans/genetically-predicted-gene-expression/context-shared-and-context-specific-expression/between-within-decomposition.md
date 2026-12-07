# Between within decomposition

Fix a gene measured on a complete finite nonempty individual-by-context array. Each
context is centered and scaled over individuals. The context mean and its residual decompose
expression, have zero grand mean and zero individual residual sums, are orthogonal as arrays,
and split the total sum of squares into between- and within-individual contributions.

For the generative model `geneticExpression`, with each individual's noise vector independent
of their genotype vector, the shared genetic effect is `β + meanEffect γ`, and the specific
effect is `γ c - meanEffect γ`; the noise is respectively its context mean and its residual.
Shifting `β` by any vector and every `γ c` by its negative preserves the model and these
deviations, so the context-specific label identifies deviations rather than an absolute
allocation between shared and context effects. This does not assert statistical identification
of effect coordinates without assumptions on the genotype design.

For exchangeable within-individual noise with common positive finite variance `σ2` and
off-diagonal Pearson correlation `ρ`, the specific noise variance is
`σ2 * (1 - ρ) * (1 - 1 / C)`, a nonincreasing function of `ρ`. Square integrability and a
probability measure make variance finite; positive variance is the domain condition for Pearson
correlation. A single context is allowed and gives zero residual variance. Sample normalization
is imposed on the observed array, while the model identities hold for every realization.

## Sources

- M. Thompson et al., "Multi-context genetic modeling of transcriptional regulation resolves novel disease loci", Nature Communications 13 (2022), 5704, Methods, "Decomposing multilevel data", Equations (1)–(5), https://doi.org/10.1038/s41467-022-33212-0.
