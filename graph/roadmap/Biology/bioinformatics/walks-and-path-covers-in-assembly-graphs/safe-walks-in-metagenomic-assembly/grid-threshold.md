# Grid threshold

For `r = n ^ β`,
`gridThreshold n β θ = max (1/2) (4 β) · n log n / (1 - exp (-KL(1/2 ‖ θ)))`. Lean conventions:
`Real.log 0 = 0` and `x / 0 = 0`.

## Sources

- Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Theorem 2, equation (11).
