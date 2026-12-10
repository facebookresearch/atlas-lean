# Ring threshold

`ringThreshold n θ = n log n / (2 (1 - exp (-KL(1/2 ‖ θ))))`, with
`KL(1/2 ‖ θ) = bernoulliKL (1/2) θ`. Lean conventions: `Real.log 0 = 0` and `x / 0 = 0`.

## Sources

- Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Theorem 1, equation (6).
