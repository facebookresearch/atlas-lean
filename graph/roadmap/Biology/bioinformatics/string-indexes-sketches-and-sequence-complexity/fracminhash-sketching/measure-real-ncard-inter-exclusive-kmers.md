# False-negative control of the test on exclusive `k`-mers

Let `G i`, `i < N`, be finite
sketches of a countable type of `k`-mers, let `k` be the `k`-mer length and `a i ∈ [0, 1]` the
ANIs, and let `X i` be random sets under `P`, each with the law `setBer(G i, a i ^ k)` of the
randomly mutated sketch `G_i^{a_i}`. Let `A ≥ 0` be the ANI threshold and `α ≤ 1` the level. If
`A ≤ a i`, then for the sample `S = ⋃ j, X j` the test on the exclusive `k`-mers of reference `i`
misses the organism with probability at most `1 - α`:

$$P\bigl(|S \cap \tilde G_i| < q(|\tilde G_i|, k, A, \alpha)\bigr) \le 1 - \alpha.$$

## Sources

- D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Sections 2.3 and 2.5 (Definition 3, Algorithms 1 and 3), https://doi.org/10.1093/bioinformatics/btae047.
