# The exclusive count of the sample is binomial

Let `G i`, `i < N`, be finite sketches of a
countable type of `k`-mers, let `k` be the `k`-mer length and `a i ∈ [0, 1]` the ANIs, and let
`X i` be random sets on a measurable space with measure `P` such that each `X i` has the law
`setBer(G i, a i ^ k)` of the randomly mutated sketch `G_i^{a_i}` (the joint law is arbitrary). For
the sample `S = ⋃ j, X j`, every `i` and every `q ∈ ℕ`,

$$P\bigl(|S \cap \tilde G_i| \ge q\bigr) =
  \sum_{j = q}^{m} \binom{m}{j} a_i^{kj} (1 - a_i^k)^{m - j}, \qquad m = |\tilde G_i|,$$

that is, `|S_i| ~ Bin(|G̃_i|, a_i ^ k)`.

## Sources

- D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Sections 2.2, 2.3 and 2.5 (Definitions 1, 2 and 4), https://doi.org/10.1093/bioinformatics/btae047.
