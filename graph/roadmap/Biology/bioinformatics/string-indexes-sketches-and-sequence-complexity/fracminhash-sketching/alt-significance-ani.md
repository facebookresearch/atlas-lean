# Alternative significance ANI

For `n` exclusive `k`-mers, the `k`-mer length `k`, an ANI
threshold `A` and a level `α`, `altSignificanceANI n k A α = L ^ (k : ℝ)⁻¹` (a real power), where
`L = binomAltLevel n (A ^ k) α = inf {p ∈ [0, 1] | 1 - α ≤ binomTail n q p}` with
`q = hypothesisBoundary n k A α` and `inf ∅ = 0`; at `k = 0` the exponent `(0 : ℝ)⁻¹` is `0`
and the value is `1`.

## Sources

- D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.6, Definition 5 and Eq. (1), https://doi.org/10.1093/bioinformatics/btae047.
