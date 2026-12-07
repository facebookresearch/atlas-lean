# Randomly mutated sketch

For a finite sketch `G` of `k`-mers, the `k`-mer length `k` and
an ANI `a ∈ [0, 1]`, `mutatedSketch G k a = setBer(G, a ^ k)` is the law of the random set
`G^a = {g ∈ G | χ_g = 1}`, where the `χ_g` are independent with `P(χ_g = 1) = a ^ k`.

## Sources

- D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.2, Definition 1, https://doi.org/10.1093/bioinformatics/btae047.
