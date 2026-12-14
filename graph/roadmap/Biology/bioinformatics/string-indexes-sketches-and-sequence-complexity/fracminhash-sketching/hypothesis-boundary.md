# Hypothesis boundary

For `n` `k`-mers, the `k`-mer length `k`, an ANI threshold `A` and a
level `α`, `hypothesisBoundary n k A α = binomQuantileCut n (A ^ k) α`: the largest `q ≤ n` with
`α ≤ binomTail n q (A ^ k) = ∑_{q ≤ j ≤ n} C(n, j) (A ^ k) ^ j (1 - A ^ k) ^ (n - j)`, and `0` if
no `q ≤ n` satisfies this inequality.

## Sources

- D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.3, Definition 3, https://doi.org/10.1093/bioinformatics/btae047.
