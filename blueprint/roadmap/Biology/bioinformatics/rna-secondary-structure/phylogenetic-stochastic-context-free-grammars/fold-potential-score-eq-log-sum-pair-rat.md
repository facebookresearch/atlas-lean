# Only the pair ratios matter

When every column has a nonzero single-nucleotide
likelihood, the single-nucleotide likelihoods cancel between the two models, and
`fps(x) = log ((∑_σ prior σ ∏_{(i, j) ∈ σ} r i j) / w)` over the secondary structures `σ` on
the `L` positions, with `r i j = P(x i, x j | T, Q₂) / (P(x i | T, Q₁) P(x j | T, Q₁))`.
