# The empirical risk is an unbiased estimate of the population risk

For a data distribution
`μ` on `𝒵`, a sample size `n ≥ 1`, a real loss `ℓ(w, z)` and a hypothesis `w` such that `ℓ(w, ·)` is
integrable under `μ`, the expected empirical risk of `w` on an i.i.d. sample `S ~ μ^{⊗n}` is its
population risk: `E[L_S(w)] = L_μ(w)`.

Source's version: a nonnegative loss, with no integrability hypothesis.

## Sources

- A. Xu and M. Raginsky, "Information-theoretic analysis of generalization capability of learning algorithms", Advances in Neural Information Processing Systems 30 (NIPS 2017) (read in the proceedings PDF at proceedings.neurips.cc), Section 3.2 (p. 3), where `L_μ(w) = E[f(S, w)]` for `f(s, w) = (1/n) ∑ᵢ ℓ(w, zᵢ)`.
