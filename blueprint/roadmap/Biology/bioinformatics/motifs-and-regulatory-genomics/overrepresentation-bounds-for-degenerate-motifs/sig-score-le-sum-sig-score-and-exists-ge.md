# Subadditivity of the Sig score of a composite motif

Let `P` be a probability measure,
and let `M` be a composite motif whose instantiation counts `X i`, `i ∈ M`, are independent
Poisson random variables with positive means `r i`, with observed counts `k i`. Then the Sig
score (`sigScore`) satisfies `Sig(M) ≤ ∑_{i ∈ M} Sig({i})`, where
`Sig({i}) = -log P(X i ≥ k i)` is the Sig score of the instantiation `i` alone. Consequently, if
`M` is nonempty, with `n = #M` instantiations, some instantiation `i ∈ M` has
`Sig({i}) ≥ Sig(M) / n`: if `Sig(M) = σ`, then `Sig({i}) ≥ σ / n`.

## Sources

- J. M. Carlson, A. Chakravarty, R. S. Khetani and R. H. Gross, "Bounded search for de novo identification of degenerate cis-regulatory elements", BMC Bioinformatics 7 (2006), 254, Lemma 2 (Eq. (5)) and Theorem 1.
