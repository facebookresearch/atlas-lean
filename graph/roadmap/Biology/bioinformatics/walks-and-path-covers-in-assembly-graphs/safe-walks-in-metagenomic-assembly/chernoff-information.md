# Chernoff information

For `P Q : S → ℝ` on a finite type,
`chernoffInformation P Q = -⨅ τ ∈ [0, 1], log (chernoffCoeff P Q τ)`, that is
`D*(P, Q) = -inf_{0 ≤ τ ≤ 1} log (∑ y, P y ^ τ * Q y ^ (1 - τ))`. Lean conventions:
`Real.log 0 = 0`, `Real.log x = Real.log |x|`, and the real infimum of a family with no lower
bound is `0`.

## Sources

- Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Section 2.4, equation (3).
