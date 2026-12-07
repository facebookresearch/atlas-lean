# Joint Prob eq mul prod div

For a secondary structure `σ` on `L` positions whose columns have nonzero single-nucleotide
likelihoods, `jointProb` is `prior σ ∏_{i < L} P(x i | T, Q₁)` times the product over the pairs
`(i, j) ∈ σ` of the ratios `P(x i, x j | T, Q₂) / (P(x i | T, Q₁) P(x j | T, Q₁))`.
