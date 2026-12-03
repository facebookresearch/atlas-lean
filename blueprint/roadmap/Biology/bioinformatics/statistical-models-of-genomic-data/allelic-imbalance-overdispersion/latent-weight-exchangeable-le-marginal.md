# Marginals cannot decrease the exchangeable weight

Let `ι` and `𝒳` be finite, `P` a
distribution on `ι → 𝒳` and `I ⊆ ι` a set of coordinates (the empty set included), and let `P_I`
be the marginal law of the coordinates in `I`, the pushforward of `P` along the restriction
`x ↦ (x i)_{i ∈ I}`. Then `λ_ℰ(P) ≤ λ_ℰ(P_I)`. If moreover `λ_ℰ(P) > 0` and
`λ_ℰ(P) = λ_ℰ(P_I)`, every exchangeable `Q'` on `I → 𝒳` with `λ_ℰ(P_I) * Q' ≤ P_I` pointwise (the
exchangeable component of `P_I`) is the marginal on `I` of an exchangeable distribution on
`ι → 𝒳`: it is `|ι|`-extendable.

A. Pearson and M. E. Lladser, *On contamination of symbolic datasets*, arXiv:2002.05592 (2020),
Theorem 3.4 (stated for nonempty `I`) and Corollary 3.5.
