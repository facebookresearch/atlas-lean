# The threshold is the inverse survival function

For `N` trials, `p ∈ [0, 1]` and a level
`f ≥ 0`, `infectionThreshold N p f` is the least `k : ℕ` with
`P(X > k) = binomTail N (k + 1) p ≤ f` for `X ~ Bin(N, p)`.

## Sources

- D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods, "Detection of EBOV infected cells", https://doi.org/10.1016/j.cell.2020.10.002.
