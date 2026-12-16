# An algorithm that ignores its sample does not overfit

For a data distribution `μ` on `𝒵`,
a sample size `n ≥ 1`, a probability measure `ν` on `𝒲` and a real loss `ℓ(w, z)` that is integrable
in `(w, z)` under `ν ⊗ μ`, the algorithm that draws its hypothesis from `ν` whatever the sample has
expected generalization error `0`.

## Sources

- derived here, from Eq. (9) of A. Xu and M. Raginsky, "Information-theoretic analysis of generalization capability of learning algorithms", Advances in Neural Information Processing Systems 30 (NIPS 2017) (read in the proceedings PDF at proceedings.neurips.cc), Section 3.2 (p. 3), for a hypothesis independent of the sample.
