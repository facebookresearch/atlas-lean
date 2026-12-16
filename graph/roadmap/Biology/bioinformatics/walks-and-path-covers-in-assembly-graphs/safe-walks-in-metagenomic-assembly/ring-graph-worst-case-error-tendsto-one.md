# Converse of the information limit on rings

Fix an error rate `θ` with `0 < θ < 1/2`,
`ε > 0`, locality radii `r n` and sampling rates `λ n ≥ 0`. If eventually the expected sample
size `m = λ |E(R_r)|` of the ring `ringGraph n (r n)` is less than `(1 - ε) m*`, with
`m* = ringThreshold n θ = n log n / (2 (1 - e^{-KL(1/2 ‖ θ)}))`, then for every sequence of
estimators `ψ n` the worst-case error probability `P_e(ψ n)` tends to `1`.

## Sources

- Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Theorem 1 (converse part), equation (6).
