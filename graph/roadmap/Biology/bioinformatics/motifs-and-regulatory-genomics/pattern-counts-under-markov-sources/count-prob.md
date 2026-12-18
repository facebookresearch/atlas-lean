# Distribution of the pattern count

For a starting function `μ` on the words of length `m`,
transition weights `π`, a language `W` and `ℓ, k : ℕ`,
`countProb μ π W ℓ k = ∑_{|x| = ℓ, N(x) = k} sourceProb μ π x`, where
`N(x) = occurrenceCount W m x`: for a text `X₁ ⋯ X_ℓ` with law `sourceProb μ π`, the probability
`P(N_ℓ = k)`.

## Sources

- G. Nuel and J.-G. Dumas, arXiv:1006.3246v4 (2012), Section 2.3, Eq. (1).
