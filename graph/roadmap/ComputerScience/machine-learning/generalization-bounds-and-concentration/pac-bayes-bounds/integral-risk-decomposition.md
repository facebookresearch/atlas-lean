# Expected population risk as empirical risk plus generalization error

For a data
distribution `μ` on `𝒵`, a sample size `n ≥ 1`, a randomized learning algorithm `κ` from samples in
`𝒵ⁿ` to hypotheses in `𝒲` and a real loss `ℓ(w, z)` that is integrable in `(w, z)` under `P_W ⊗ μ`
and such that each `ℓ(w, sᵢ)` is integrable in `(s, w)` under `P_{S,W}`,
`E[L_μ(W)] = E[L_S(W)] + gen(μ, κ)`, with both expectations under `P_{S,W}`.

Source's version: a nonnegative loss, with no integrability hypothesis.

## Sources

- A. Xu and M. Raginsky, "Information-theoretic analysis of generalization capability of learning algorithms", Advances in Neural Information Processing Systems 30 (NIPS 2017) (read in the proceedings PDF at proceedings.neurips.cc), Section 1, Eq. (5) (p. 2).
