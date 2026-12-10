# Latent weight of a model class

For a set `𝒬` of probability distributions on a type `Ω`
(the model class; elements of `StdSimplex ℝ Ω`, the finitely supported distributions, which are
all the distributions when `Ω` is finite) and a distribution `P` on `Ω`, the latent weight of `𝒬`
in `P` is `λ_𝒬(P) = sup {λ ∈ [0, 1] : for some Q ∈ 𝒬, λ * Q ω ≤ P ω for every ω ∈ Ω}`. The set
is bounded above by `1`; for `𝒬 = ∅` the set is empty and the value is `sSup ∅ = 0`.

A. Pearson and M. E. Lladser, *On contamination of symbolic datasets*, arXiv:2002.05592 (2020),
Definition 2.1.
