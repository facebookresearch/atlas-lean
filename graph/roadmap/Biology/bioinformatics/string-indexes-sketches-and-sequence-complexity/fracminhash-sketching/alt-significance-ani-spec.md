# Characterization of the alternative significance ANI

Let `n` be the number of exclusive
`k`-mers, `k ≠ 0` the `k`-mer length, `A ∈ [0, 1]` the ANI threshold and `1 / 2 ≤ α < 1` the
level, and assume that `q = q(n, k, A, α) ≥ 1`. Then `a^α = altSignificanceANI n k A α` lies in
`(0, 1)`, it solves `P(Bin(n, (a^α) ^ k) ≥ q) = 1 - α`, it is the only ANI in `[0, 1]` that does,
it satisfies `a^α ≤ A`, and every ANI `a ∈ [0, 1]` with `a < a^α` gives
`P(Bin(n, a ^ k) ≥ q) < 1 - α`.

## Sources

- D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.6, Definition 5 and Eq. (1), https://doi.org/10.1093/bioinformatics/btae047.
