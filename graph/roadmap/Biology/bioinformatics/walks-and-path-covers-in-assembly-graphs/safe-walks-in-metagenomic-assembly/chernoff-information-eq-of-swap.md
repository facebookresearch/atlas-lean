# Chernoff information of an exchanged pair

For nonnegative `P` and `Q` on a finite type
whose Bhattacharyya coefficient `∑ y, √(P y * Q y)` is positive, and a permutation `σ` of `S`
with `P (σ y) = Q y` and `Q (σ y) = P y` for every `y`,
`chernoffInformation P Q = -log (∑ y, √(P y * Q y))`, the value at `τ = 1/2` of
`-log (chernoffCoeff P Q τ)`.

## Sources

- Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Section 2.4, equation (3), and Theorem 5, equation (16).
