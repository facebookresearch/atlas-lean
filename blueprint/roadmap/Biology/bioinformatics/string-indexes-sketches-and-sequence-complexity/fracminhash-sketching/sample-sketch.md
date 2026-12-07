# Randomly mutated sample sketch

For `N` finite reference sketches `G i`, the `k`-mer
length `k` and ANIs `a i ∈ [0, 1]`, `sampleSketch G k a` is the law of the union
`S = ⋃ i, G_i^{a_i}` of independent randomly mutated sketches: the pushforward of the product
measure `Measure.pi fun i => mutatedSketch (G i) k (a i)` on `Fin N → Set κ` by
`T ↦ ⋃ i, T i`.

## Sources

- D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.2, Definition 2, https://doi.org/10.1093/bioinformatics/btae047.
