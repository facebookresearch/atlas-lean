# Acceptance probability of the test at and under the alternative significance ANI

Let
`G i`, `i < N`, be finite sketches of a countable type of `k`-mers, let `k ≠ 0` be the `k`-mer
length and `a i ∈ [0, 1]` the ANIs, and let `X i` be random sets under `P`, each with the law
`setBer(G i, a i ^ k)` of the randomly mutated sketch `G_i^{a_i}`; let `S = ⋃ j, X j`. Let
`A ∈ [0, 1]` be the ANI threshold and `1 / 2 ≤ α < 1` the level, let `n = |G̃_i|`, and assume that
`q = q(n, k, A, α) ≥ 1`. If `a i = a^α = altSignificanceANI n k A α`, the test on the exclusive
`k`-mers of reference `i` accepts with probability exactly `1 - α`; if `a i < a^α`, it accepts, a
false positive at the threshold `A`, with probability less than `1 - α`.

## Sources

- D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.6, Definition 5 and Eq. (1), https://doi.org/10.1093/bioinformatics/btae047.
